module

public import Tmux.Proofs.Normalize
import all Tmux.Model

/-! Graph laws apply to successful assembly of the four native listings. The input can
span multiple instants. No theorem here assumes or concludes that a target is still live. -/

namespace Tmux.Snapshot

/-- A successful bind exposes an actual witness from its first operation. -/
private theorem success {α β : Type} {first : Except Error α} {next : α → Except Error β}
    {y : β} (ok : (first >>= next) = .ok y) :
    ∃ x, first = .ok x ∧ next x = .ok y := by
  cases first with
  | error _ => contradiction
  | ok x => exact ⟨x, rfl, ok⟩

/-- Keep a state invariant and one fact per input, including the final successful row. -/
private theorem checked_fold {α β : Type} {step : β → α → Except Error β}
    {start last : β} {rows : Array α} (valid : β → Prop) (test : α → Prop)
    (initial : valid start)
    (advance : ∀ value row next, row ∈ rows → valid value →
      step value row = .ok next → valid next ∧ test row)
    (ok : rows.foldlM step start = .ok last) :
    valid last ∧ ∀ row ∈ rows, test row := by
  rw [← Array.foldlM_toList] at ok
  suffices check : ∀ (rest : List α) (v : β), (∀ row ∈ rest, row ∈ rows) → valid v →
      rest.foldlM step v = .ok last → valid last ∧ ∀ row ∈ rest, test row by
    simpa using check rows.toList start (by simp) initial ok
  intro rest
  induction rest with
  | nil =>
    intro v _ good result
    change Except.ok v = Except.ok last at result
    cases result
    exact ⟨good, by simp⟩
  | cons row rest ih =>
    intro v included good result
    rw [List.foldlM_cons] at result
    obtain ⟨next, taken, tail⟩ := success result
    obtain ⟨nextGood, passes⟩ := advance v row next (included row (by simp)) good taken
    obtain ⟨lastGood, allRest⟩ := ih next (fun a ha => included a (by simp [ha])) nextGood tail
    exact ⟨lastGood, by simpa using And.intro passes allRest⟩

/-- An index cannot contain a link that was absent from the native listing. -/
private def Listed (data : Listings) (index : Placements) : Prop :=
  ∀ (slot : Slot) (link : WindowLink), index.slots[slot]? = some link →
    link ∈ data.windows.map Prod.fst

/-- Placements resolve to observed sessions and carry exactly the listed window identity. -/
private theorem placed {data : Listings} {ss : Internal.Table SessionId Session}
    {index : Placements} (ok : data.windows.foldlM (place ss) {} = .ok index) :
    Listed data index ∧ ∀ pair ∈ data.windows,
      ss.index.contains pair.1.sessionId ∧ pair.1.windowId = pair.2.id := by
  refine checked_fold (Listed data) (fun pair =>
    ss.index.contains pair.1.sessionId ∧ pair.1.windowId = pair.2.id) ?_ ?_ ok
  · simp [Listed]
  · rintro idx ⟨l, w⟩ next member prev result
    unfold place at result
    dsimp only at result
    split at result <;> try contradiction
    split at result <;> try contradiction
    change Except.ok _ = Except.ok next at result
    cases result
    refine ⟨?_, by simp_all⟩
    intro slot link lookup
    simp only [Std.HashMap.getElem?_insert] at lookup
    split at lookup
    · cases lookup
      exact Array.mem_map.mpr ⟨(l, w), member, rfl⟩
    · exact prev slot link lookup

/-- A pane row inherits its actual link and names the same parent window. -/
private theorem observed {data : Listings} {index : Placements} {seen : Appearances}
    (listed : Listed data index) (ok : data.panes.foldlM (observe index) {} = .ok seen) :
    ∀ o ∈ data.panes, o.link ∈ data.windows.map Prod.fst ∧ o.pane.windowId = o.link.windowId := by
  refine (checked_fold (fun _ => True) (fun o =>
    o.link ∈ data.windows.map Prod.fst ∧ o.pane.windowId = o.link.windowId) trivial ?_ ok).2
  intro before o next _ _ result
  unfold observe at result
  dsimp only at result
  split at result <;> try contradiction
  rename_i checked
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  exact ⟨trivial, listed _ _ checked.1, checked.2⟩

/--
Stored identity and parent invariants. The three entity arrays have distinct keys.
The physical pane order follows the first appearance under an observed link.
-/
public structure WellFormed (s : Snapshot) : Prop where
  /-- The global session selection contains no repeated session ID. -/
  sessions : (s.sessions.toArray.toList.map Session.id).Nodup
  /-- Sharing a window does not duplicate a physical window. -/
  windows : (s.windows.toArray.toList.map Window.id).Nodup
  /-- Selecting all panes visits each physical pane ID at most once. -/
  panes : (s.panes.toArray.toList.map Pane.id).Nodup
  /-- The observed traversal determines the precise order of those IDs. -/
  paneOrder : s.panes.toArray.toList.map Pane.id =
    (s.paneOccurrences.toArray.toList.map (fun o => o.pane.id)).eraseDups
  /-- The session index covers exactly the observed identities. -/
  sessionIndexed : ∀ id, (s.findSession? id).isSome = true ↔
    id ∈ s.sessions.toArray.toList.map Session.id
  /-- The window index covers exactly the observed identities. -/
  windowIndexed : ∀ id, (s.findWindow? id).isSome = true ↔
    id ∈ s.windows.toArray.toList.map Window.id
  /-- The pane index covers exactly the observed identities. -/
  indexed : ∀ id, (s.findPane? id).isSome = true ↔ id ∈ s.panes.toArray.toList.map Pane.id
  /-- Session-keyed placement lookups match the full link array. -/
  linksBySession_spec : ∀ sid l, l ∈ (s.windowLinksIn sid).toArray ↔
    l ∈ s.windowLinks.toArray ∧ l.sessionId = sid
  /-- Window-keyed placement lookups match the full link array. -/
  linksByWindow_spec : ∀ wid l, l ∈ (s.windowLinksFor wid).toArray ↔
    l ∈ s.windowLinks.toArray ∧ l.windowId = wid
  /-- Window-keyed pane lookups match the physical pane array. -/
  panesByWindow_spec : ∀ wid p, p ∈ (s.panesIn wid).toArray ↔
    p ∈ s.panes.toArray ∧ p.windowId = wid
  /-- Session-keyed client lookups match the attached client array. -/
  clientsBySession_spec : ∀ sid c, c ∈ (s.clientsIn sid).toArray ↔
    c ∈ s.attachedClients.toArray ∧ c.sessionId = some sid
  /-- Both endpoints of every link are present. -/
  endpoints : ∀ l ∈ s.windowLinks.toArray, s.has l.sessionId ∧ s.has l.windowId
  /-- Each contextual appearance agrees with an observed placement. -/
  parents : ∀ o ∈ s.paneOccurrences.toArray,
    o.link ∈ s.windowLinks.toArray ∧ o.pane.windowId = o.link.windowId
  /-- Clients that report a session have a corresponding observed session. -/
  clients : ∀ c ∈ s.attachedClients.toArray, ∀ id, c.sessionId = some id → s.has id

/--
Successful assembly preserves every placement, occurrence and client in source order.
The normalized physical arrays and the parent references satisfy {name}`WellFormed`.
-/
public theorem ofListings_spec {data : Listings} {s : Snapshot}
    (ok : ofListings data = .ok s) :
    WellFormed s ∧ s.windowLinks.toArray = data.windows.map Prod.fst ∧
      s.paneOccurrences.toArray = data.panes ∧ s.attachedClients.toArray = data.clients := by
  unfold ofListings at ok
  obtain ⟨ss, sessions, ok⟩ := success ok
  obtain ⟨ws, windows, ok⟩ := success ok
  obtain ⟨ps, panes, ok⟩ := success ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨index, slots, ok⟩ := success ok
  split at ok <;> try contradiction
  obtain ⟨total, _, ok⟩ := success ok
  obtain ⟨seen, occurrences, ok⟩ := success ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i clients
  change Except.ok _ = Except.ok s at ok
  cases ok
  obtain ⟨orderS, hs, is⟩ := Internal.Table.normalize_spec sessions
  obtain ⟨orderW, hw, iw⟩ := Internal.Table.normalize_spec windows
  obtain ⟨order, hp, ip⟩ := Internal.Table.normalize_spec panes
  obtain ⟨listed, endpoints⟩ := placed slots
  refine ⟨⟨hs, hw, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, observed listed occurrences, ?_⟩,
    rfl, rfl, rfl⟩
  · simpa [Snapshot.panes, paneOccurrences, Function.comp_def] using order
  · intro id
    change ss.index[id]?.isSome = true ↔ id ∈ ss.rows.toList.map Session.id
    rw [orderS, List.mem_eraseDups]
    exact is id
  · intro id
    change ws.index[id]?.isSome = true ↔ id ∈ ws.rows.toList.map Window.id
    rw [orderW, List.mem_eraseDups]
    exact iw id
  · intro id
    change ps.index[id]?.isSome = true ↔ id ∈ ps.rows.toList.map Pane.id
    rw [order, List.mem_eraseDups]
    exact ip id
  · intro sid l
    simpa [windowLinksIn, windowLinks] using
      Internal.groupBy_spec (fun l => some l.sessionId) (data.windows.map Prod.fst) sid l
  · intro wid l
    simpa [windowLinksFor, windowLinks] using
      Internal.groupBy_spec (fun l => some l.windowId) (data.windows.map Prod.fst) wid l
  · intro wid p
    simpa [panesIn, Snapshot.panes] using
      Internal.groupBy_spec (fun p => some p.windowId) ps.rows wid p
  · intro sid c
    simpa [clientsIn, attachedClients] using
      Internal.groupBy_spec AttachedClient.sessionId data.clients sid c
  · intro l member
    change l ∈ data.windows.map Prod.fst at member
    obtain ⟨⟨link, window⟩, present, rfl⟩ := Array.mem_map.mp member
    obtain ⟨session, same⟩ := endpoints (link, window) present
    refine ⟨session, ?_⟩
    change ws.index.contains link.windowId = true
    rw [Std.HashMap.contains_iff_mem, Std.HashMap.mem_iff_isSome_getElem?, iw]
    have row : window ∈ data.windows.map Prod.snd :=
      Array.mem_map.mpr ⟨(link, window), present, rfl⟩
    exact List.mem_map.mpr ⟨window, by simpa using row, same.symm⟩
  · intro client member id attached
    change client ∈ data.clients at member
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
    have valid := Array.all_eq_true.mp clients i hi
    change ss.index.contains id = true
    simpa [known, attached] using valid

/-- Adding acquisition times and connection provenance leaves the stored graph unchanged. -/
public theorem WellFormed.stamp {s : Snapshot} (h : WellFormed s) (token : IO.Ref Unit)
    (acquired : Acquisition) : WellFormed (Internal.stamp s token acquired) :=
  ⟨h.sessions, h.windows, h.panes, h.paneOrder, h.sessionIndexed, h.windowIndexed, h.indexed,
    h.linksBySession_spec, h.linksByWindow_spec, h.panesByWindow_spec, h.clientsBySession_spec,
    h.endpoints, h.parents, h.clients⟩

end Tmux.Snapshot
