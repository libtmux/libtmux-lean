module

public import Tmux.Layout
import all Tmux.Layout

/-! Observable properties of the pane inventory and tiled geometry in both native encodings. -/

namespace Tmux.Layout

/-- Internal invariant on {name}`Seen.panes`. -/
private def SeenInv (s : Seen) : Prop :=
  (s.panes.toList.map (·.id)).Nodup ∧ ∀ p ∈ s.panes.toList, p.geometry.valid = true

/-- {name}`recordMeta` only appends the validated leaf to {name}`Seen.panes`. -/
private theorem recordMeta_panes {s next : Seen} {p : LayoutPane}
    (ok : recordMeta s p = .ok next) : next.panes = s.panes.push p := by
  unfold recordMeta at ok
  cases hm : p.metadata with
  | legacy =>
    rw [hm] at ok
    dsimp only at ok
    injection ok with h; rw [← h]
  | json index active last =>
    rw [hm] at ok
    dsimp only at ok
    split at ok; · contradiction
    split at ok; · contradiction
    cases last with
    | none =>
      dsimp only at ok
      injection ok with h; rw [← h]
    | some n =>
      dsimp only at ok
      split at ok; · contradiction
      injection ok with h; rw [← h]

/-- Pushing a validated, fresh leaf preserves {name}`SeenInv` and strictly grows {lit}`panes`. -/
private theorem push_spec {p : LayoutPane} {s : Seen} (inv : SeenInv s)
    (hvalid : p.geometry.valid = true)
    (hfresh : ∀ q ∈ s.panes.toList, q.id ≠ p.id) :
    SeenInv { s with panes := s.panes.push p } ∧
      s.panes.size < (s.panes.push p).size := by
  constructor
  · constructor
    · rw [Array.toList_push, List.map_append, List.map_singleton]
      refine List.nodup_append.mpr ⟨inv.1, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_map] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      simp only [List.mem_singleton] at hb
      subst hb
      exact hfresh q hq
    · intro q hq
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact inv.2 q hq
      · exact hvalid
  · simp

/-- Visiting a leaf preserves {name}`SeenInv`, strictly grows {lit}`panes`, and produces a valid
optional tile. -/
private theorem visit_spec {p : LayoutPane} {z : Option Nat} {s s' : Seen} {tile? : Option Tile}
    (inv : SeenInv s) (ok : visit p z s = .ok (tile?, s')) :
    SeenInv s' ∧ s.panes.size < s'.panes.size ∧ ∀ t, tile? = some t → Tile.Valid t := by
  unfold visit at ok
  split at ok; · contradiction
  split at ok; · contradiction
  rename_i hvalid
  have hvalid' : p.geometry.valid = true := by
    cases h : p.geometry.valid <;> simp [h] at hvalid ⊢
  split at ok; · contradiction
  rename_i hdup
  have hfresh : ∀ q ∈ s.panes.toList, q.id ≠ p.id := by
    intro q hq heq
    have hany : s.panes.any (·.id == p.id) = true := by
      rw [Array.any_eq_true]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      exact ⟨i, by simpa using hi, by simpa using heq⟩
    exact hdup hany
  cases hm : recordMeta s p with
  | error e => rw [hm] at ok; contradiction
  | ok next =>
    rw [hm] at ok
    have hpanes : next.panes = s.panes.push p := recordMeta_panes hm
    obtain ⟨invPush, hszPush⟩ := push_spec inv hvalid' hfresh
    cases z with
    | none =>
      injection ok with hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨⟨by rw [hpanes]; exact invPush.1, by rw [hpanes]; exact invPush.2⟩,
        by rw [hpanes]; exact hszPush,
        fun t ht => by injection ht with h; subst h; exact .pane hvalid'⟩
    | some layer =>
      dsimp only at ok
      split at ok; · contradiction
      injection ok with hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ⟨⟨by show (next.panes.toList.map (·.id)).Nodup; rw [hpanes]; exact invPush.1,
              by show ∀ q ∈ next.panes.toList, q.geometry.valid = true
                 rw [hpanes]; exact invPush.2⟩,
        by show s.panes.size < next.panes.size; rw [hpanes]; exact hszPush,
        fun _ h => by contradiction⟩

/-- Extract the intermediate result of a successful {name}`Except` bind. -/
private theorem except_bind_ok {α β : Type} {x : Except Error α} {k : α → Except Error β}
    {b : β} (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error e => contradiction
  | ok a => exact ⟨a, rfl, h⟩

/-- Extract the intermediate result of a successful {name}`Check` bind. -/
private theorem check_bind_ok {α β : Type} {x : Check α} {k : α → Check β}
    {s s' : Seen} {b : β} (h : (x >>= k) s = .ok (b, s')) :
    ∃ a s1, x s = .ok (a, s1) ∧ k a s1 = .ok (b, s') := by
  dsimp only [bind, StateT.bind, Except.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; contradiction
  | ok res =>
    obtain ⟨a, s1⟩ := res
    rw [hx] at h
    exact ⟨a, s1, rfl, h⟩

/-- Stepping a list of child partitions preserves {name}`SeenInv`, preserves validity of collected
tiles, and grows {lit}`panes`. -/
private theorem partition_list_spec {stack : Array LayoutPane} {depth : Nat}
    (step_ih : ∀ (c : Cell) (s s' : Seen) (tile? : Option Tile),
      SeenInv s → partition stack c depth s = .ok (tile?, s') →
      SeenInv s' ∧ s.panes.size < s'.panes.size ∧ ∀ t, tile? = some t → Tile.Valid t) :
    ∀ (cells : List Cell) (s s' : Seen) (acc acc' : Array Tile),
      SeenInv s → (∀ t ∈ acc.toList, Tile.Valid t) →
      cells.foldlM (m := Check) (fun out child => do
        match ← partition stack child depth with
        | some tile => return out.push tile
        | none => return out) acc s = .ok (acc', s') →
      SeenInv s' ∧ s.panes.size ≤ s'.panes.size ∧
        (0 < cells.length → s.panes.size < s'.panes.size) ∧
        ∀ t ∈ acc'.toList, Tile.Valid t := by
  intro cells
  induction cells with
  | nil =>
    intro s s' acc acc' inv valid h
    rw [List.foldlM_nil] at h
    injection h with hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨inv, Nat.le_refl _, fun hc => by simp at hc, valid⟩
  | cons c rest ih =>
    intro s s' acc acc' inv valid h
    rw [List.foldlM_cons] at h
    obtain ⟨mid, s1, hstep, hrest⟩ := check_bind_ok h
    obtain ⟨tile?, s0, hp, hmatch⟩ := check_bind_ok hstep
    obtain ⟨inv0, hgrow0, htile0⟩ := step_ih c s s0 tile? inv hp
    cases tile? with
    | none =>
      injection hmatch with hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      obtain ⟨inv', hle', _, hvalid'⟩ := ih s0 s' acc acc' inv0 valid hrest
      exact ⟨inv', Nat.le_of_lt (Nat.lt_of_lt_of_le hgrow0 hle'),
        fun _ => Nat.lt_of_lt_of_le hgrow0 hle', hvalid'⟩
    | some tile =>
      injection hmatch with hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      have valid1 : ∀ t ∈ (acc.push tile).toList, Tile.Valid t := by
        intro t ht
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact valid t ht
        · exact htile0 _ rfl
      obtain ⟨inv', hle', _, hvalid'⟩ := ih s0 s' (acc.push tile) acc' inv0 valid1 hrest
      exact ⟨inv', Nat.le_of_lt (Nat.lt_of_lt_of_le hgrow0 hle'),
        fun _ => Nat.lt_of_lt_of_le hgrow0 hle', hvalid'⟩

/-- Every successful partition preserves {name}`SeenInv`, visits at least one pane, and produces
a geometrically valid {name}`Tile` when any tiled leaf remains. -/
private theorem partition_spec (stack : Array LayoutPane) (cell : Cell) (depth : Nat)
    {s s' : Seen} {tile? : Option Tile}
    (inv : SeenInv s) (ok : partition stack cell depth s = .ok (tile?, s')) :
    SeenInv s' ∧ s.panes.size < s'.panes.size ∧ ∀ t, tile? = some t → Tile.Valid t := by
  induction depth generalizing cell s s' tile? with
  | zero =>
    rw [partition] at ok
    simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at ok
  | succ d ih =>
    cases cell with
    | leaf p z =>
      rw [partition] at ok
      exact visit_spec inv ok
    | branch g across cells =>
      rw [partition] at ok
      by_cases hcond : !(g.valid && decide (cells.size ≥ 2))
      · simp [hcond, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map,
          Except.map] at ok
      simp only [hcond] at ok
      have ⟨hgvalid, hsize⟩ : g.valid = true ∧ cells.size ≥ 2 := by
        cases hgv : g.valid <;> cases hsz : decide (cells.size ≥ 2) <;>
          simp [hgv, hsz] at hcond
        exact ⟨rfl, of_decide_eq_true hsz⟩
      obtain ⟨children, s1, hfold, ok⟩ := check_bind_ok ok
      obtain ⟨inv1, _, hgrow, hvalid⟩ :=
        partition_list_spec (fun c s s' t' hinv hp => ih c hinv hp)
          cells.toList s s1 #[] children inv (by simp) hfold
      have hpos : 0 < cells.toList.length := by
        simpa using Nat.lt_of_lt_of_le (by decide) hsize
      have hstrict := hgrow hpos
      cases hemp : children.isEmpty with
      | true =>
        simp only [hemp, ↓reduceIte] at ok
        injection ok with hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨inv1, hstrict, fun _ h => by contradiction⟩
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at ok
        cases hcov : covers g across (children.map Tile.bounds) with
        | false =>
          simp [hcov, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map,
            Except.map] at ok
        | true =>
          simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
          by_cases h1 : children.size = 1
          · simp only [h1, ↓reduceDIte] at ok
            injection ok with hp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            exact ⟨inv1, hstrict, fun t ht => by
              injection ht with h; subst h
              exact hvalid children[0] (by simp)⟩
          · simp only [h1, ↓reduceDIte] at ok
            injection ok with hp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            have hsz0 : children.size ≠ 0 := by
              intro hz; simp [Array.isEmpty_iff_size_eq_zero.mpr hz] at hemp
            exact ⟨inv1, hstrict, fun t ht => by
              injection ht with h; subst h
              exact .split hgvalid (by omega) hcov hvalid⟩

/-- Extract the validated partition output from a successful {name}`assemble`. -/
private theorem assemble_spec {source : String} {layout : Layout}
    (ok : assemble source = .ok layout) :
    layout.WellFormed ∧ ∀ root, layout.tiles = some root → Tile.Valid root := by
  unfold assemble at ok
  by_cases hb : source.utf8ByteSize > 65536
  · simp [hb, throw, throwThe, MonadExceptOf.throw] at ok
  simp only [hb, ↓reduceIte] at ok
  obtain ⟨⟨isJson, tree, stack⟩, _, ok⟩ := except_bind_ok ok
  obtain ⟨⟨tiles, state⟩, hpart, ok⟩ := except_bind_ok ok
  have inv0 : SeenInv {} := ⟨List.nodup_nil, by simp⟩
  obtain ⟨inv, hpos, htile⟩ := partition_spec stack tree 32 inv0 hpart
  dsimp only [throw, throwThe, MonadExceptOf.throw] at ok
  have not_err {c : Bool} {msg : Error} {k : Except Error Layout}
      (hk : (if c then Except.error msg else k) = .ok layout) : k = .ok layout := by
    cases c with
    | true => contradiction
    | false => exact hk
  have ok := not_err (not_err (not_err (not_err ok)))
  injection ok with hlay
  subst hlay
  exact ⟨⟨hpos, inv.1, inv.2⟩, htile⟩

/-- Both decoders guarantee {name}`WellFormed` directly from assembly without a redundant check. -/
public theorem wellFormed_of_parse {source : String} {layout : Layout}
    (ok : parse source = .ok layout) : layout.WellFormed :=
  (assemble_spec ok).1

/-- Each pane identity occurs at most once across tiled and floating panes. -/
public theorem nodup_of_parse {source : String} {layout : Layout}
    (ok : parse source = .ok layout) : (layout.panes.toList.map (·.id)).Nodup :=
  (wellFormed_of_parse ok).2.1

/-- Any tiled root tree returned by {name}`parse` satisfies {name}`Tile.Valid`. -/
public theorem tileValid_of_parse {source : String} {layout : Layout} {root : Tile}
    (ok : parse source = .ok layout) (ht : layout.tiles = some root) : Tile.Valid root :=
  (assemble_spec ok).2 root ht

end Tmux.Layout
