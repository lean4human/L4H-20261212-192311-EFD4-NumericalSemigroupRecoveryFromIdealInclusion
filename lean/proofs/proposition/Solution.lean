import Target

private abbrev Ideals (S : AddSubmonoid ℕ) := ↥(casabellaQ62NormalizedIdeals S)
private abbrev Gaps (S : AddSubmonoid ℕ) := {n : ℕ // n ∉ S}

private def baseIdeal (S : AddSubmonoid ℕ) : Ideals S :=
  ⟨S, S.zero_mem, fun _ ha _ hb => S.add_mem ha hb⟩

private theorem base_subset {S : AddSubmonoid ℕ} (I : Ideals S) :
    (baseIdeal S).val ⊆ I.val := by
  intro a ha
  simpa using I.property.2 0 I.property.1 a ha

private def idealUnion {S : AddSubmonoid ℕ} (I J : Ideals S) : Ideals S :=
  ⟨I.val ∪ J.val, Or.inl I.property.1, fun _ ha _ hs =>
    ha.elim (fun h => Or.inl (I.property.2 _ h _ hs))
      (fun h => Or.inr (J.property.2 _ h _ hs))⟩

private def principal (S : AddSubmonoid ℕ) (g : ℕ) : Ideals S :=
  ⟨{n | n ∈ S ∨ ∃ s ∈ S, n = g + s},
    Or.inl S.zero_mem, by
      intro n hn a ha
      rcases hn with hs | ⟨b, hb, rfl⟩
      · exact Or.inl (S.add_mem hs ha)
      · exact Or.inr ⟨b + a, S.add_mem hb ha, Nat.add_assoc g b a⟩⟩

private theorem mem_principal (S : AddSubmonoid ℕ) (g : ℕ) :
    g ∈ (principal S g).val := Or.inr ⟨0, S.zero_mem, (Nat.add_zero g).symm⟩

private theorem principal_subset {S : AddSubmonoid ℕ} {g : ℕ} {I : Ideals S} :
    (principal S g).val ⊆ I.val ↔ g ∈ I.val := by
  constructor
  · intro h
    exact h (mem_principal S g)
  · intro hg n hn
    rcases hn with hs | ⟨s, hs, rfl⟩
    · exact base_subset I hs
    · exact I.property.2 g hg s hs

private def irreducibleIdeal {S : AddSubmonoid ℕ} (I : Ideals S) : Prop :=
  I ≠ baseIdeal S ∧ ∀ J K : Ideals S, idealUnion J K = I → J = I ∨ K = I

private theorem irreducible_principal {S : AddSubmonoid ℕ} (g : Gaps S) :
    irreducibleIdeal (principal S g.val) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := mem_principal S g.val
    rw [h] at this
    exact g.property this
  · intro J K h
    have hg := mem_principal S g.val
    rw [← h] at hg
    rcases hg with hg | hg
    · exact Or.inl (Subtype.ext (Set.Subset.antisymm
        (by rw [← h]; exact Set.subset_union_left) (principal_subset.mpr hg)))
    · exact Or.inr (Subtype.ext (Set.Subset.antisymm
        (by rw [← h]; exact Set.subset_union_right) (principal_subset.mpr hg)))

private theorem principal_injective (S : AddSubmonoid ℕ) :
    Function.Injective (fun g : Gaps S => principal S g.val) := by
  intro g h he
  have hg := mem_principal S g.val
  have hh := mem_principal S h.val
  change principal S g.val = principal S h.val at he
  rw [he] at hg
  rw [← he] at hh
  rcases hg with hS | ⟨a, _, ha⟩
  · exact (g.property hS).elim
  rcases hh with hS | ⟨b, _, hb⟩
  · exact (h.property hS).elim
  exact Subtype.ext (by omega)

private theorem irreducible_exists_gap {S : AddSubmonoid ℕ} {I : Ideals S}
    (hI : irreducibleIdeal I) : ∃ g : Gaps S, principal S g.val = I := by
  classical
  have hex : ∃ n, n ∈ I.val ∧ n ∉ S := by
    by_contra h
    push Not at h
    exact hI.1 (Subtype.ext (Set.Subset.antisymm h (base_subset I)))
  let g := Nat.find hex
  have hgI : g ∈ I.val := (Nat.find_spec hex).1
  have hgS : g ∉ S := (Nat.find_spec hex).2
  have hgpos : g ≠ 0 := fun h => hgS (h.symm ▸ S.zero_mem)
  let J : Ideals S := ⟨I.val \ {g}, ⟨I.property.1, hgpos.symm⟩, by
    intro a ha s hs
    refine ⟨I.property.2 a ha.1 s hs, ?_⟩
    intro he
    have heq : a + s = g := he
    by_cases haS : a ∈ S
    · exact hgS (heq ▸ S.add_mem haS hs)
    · have hge : g ≤ a := Nat.find_min' hex ⟨ha.1, haS⟩
      exact ha.2 (show a = g by omega)⟩
  have hUnion : idealUnion (principal S g) J = I := by
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      exact hx.elim (fun hm => principal_subset.mpr hgI hm) (fun hm => hm.1)
    · intro hx
      by_cases he : x = g
      · exact Or.inl (he ▸ mem_principal S g)
      · exact Or.inr ⟨hx, he⟩
  refine ⟨⟨g, hgS⟩, (hI.2 _ _ hUnion).resolve_right ?_⟩
  intro hJI
  have hgJ : g ∈ J.val := hJI ▸ hgI
  exact hgJ.2 rfl

private theorem base_preserved {S T : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, I.val ⊆ J.val ↔ (e I).val ⊆ (e J).val) :
    e (baseIdeal S) = baseIdeal T := by
  apply Subtype.ext
  apply Set.Subset.antisymm _ (base_subset _)
  simpa using (he (baseIdeal S) (e.symm (baseIdeal T))).mp (base_subset _)

private theorem union_preserved {S T : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, I.val ⊆ J.val ↔ (e I).val ⊆ (e J).val)
    (I J : Ideals S) : e (idealUnion I J) = idealUnion (e I) (e J) := by
  have hUpper : ∀ {K : Ideals S}, I.val ⊆ K.val → J.val ⊆ K.val →
      (idealUnion I J).val ⊆ K.val := fun hI hJ => Set.union_subset hI hJ
  have hI : I.val ⊆ (e.symm (idealUnion (e I) (e J))).val :=
    (he _ _).mpr (by rw [e.apply_symm_apply]; exact Set.subset_union_left)
  have hJ : J.val ⊆ (e.symm (idealUnion (e I) (e J))).val :=
    (he _ _).mpr (by rw [e.apply_symm_apply]; exact Set.subset_union_right)
  apply Subtype.ext
  apply Set.Subset.antisymm
  · simpa using (he _ _).mp (hUpper hI hJ)
  · exact Set.union_subset ((he _ _).mp Set.subset_union_left)
      ((he _ _).mp Set.subset_union_right)

private theorem irreducible_preserved {S T : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, I.val ⊆ J.val ↔ (e I).val ⊆ (e J).val)
    {I : Ideals S} (hI : irreducibleIdeal I) : irreducibleIdeal (e I) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact hI.1 (e.injective (h.trans (base_preserved e he).symm))
  · intro J K h
    have h' : idealUnion (e.symm J) (e.symm K) = I :=
      e.injective (by rw [union_preserved e he, e.apply_symm_apply, e.apply_symm_apply, h])
    rcases hI.2 _ _ h' with hJ | hK
    · exact Or.inl (by simpa using congrArg e hJ)
    · exact Or.inr (by simpa using congrArg e hK)

private def gapLE {S : AddSubmonoid ℕ} (g h : Gaps S) : Prop :=
  ∃ a ∈ S, h.val = g.val + a

private theorem principal_order {S : AddSubmonoid ℕ} (g h : Gaps S) :
    (principal S h.val).val ⊆ (principal S g.val).val ↔ gapLE g h := by
  rw [principal_subset]
  exact or_iff_right h.property

private noncomputable def principalEquiv (S : AddSubmonoid ℕ) :
    Gaps S ≃ {I : Ideals S // irreducibleIdeal I} :=
  Equiv.ofBijective (fun g => ⟨principal S g.val, irreducible_principal g⟩)
    ⟨fun _ _ h => principal_injective S (congrArg Subtype.val h), by
      intro I
      obtain ⟨g, hg⟩ := irreducible_exists_gap I.property
      exact ⟨g, Subtype.ext hg⟩⟩

private theorem gap_order_equiv {S T : AddSubmonoid ℕ} (e : Ideals S ≃ Ideals T)
    (he : ∀ I J, I.val ⊆ J.val ↔ (e I).val ⊆ (e J).val) :
    ∃ f : Gaps S ≃ Gaps T, ∀ g h, gapLE g h ↔ gapLE (f g) (f h) := by
  classical
  have hs : ∀ I J, I.val ⊆ J.val ↔ (e.symm I).val ⊆ (e.symm J).val := by
    intro I J
    simpa using (he (e.symm I) (e.symm J)).symm
  let ei : {I : Ideals S // irreducibleIdeal I} ≃ {J : Ideals T // irreducibleIdeal J} :=
    { toFun := fun I => ⟨e I.val, irreducible_preserved e he I.property⟩
      invFun := fun J => ⟨e.symm J.val, irreducible_preserved e.symm hs J.property⟩
      left_inv := fun I => Subtype.ext (e.symm_apply_apply I.val)
      right_inv := fun J => Subtype.ext (e.apply_symm_apply J.val) }
  let f := (principalEquiv S).trans (ei.trans (principalEquiv T).symm)
  have hf (g : Gaps S) : principal T (f g).val = e (principal S g.val) :=
    congrArg Subtype.val ((principalEquiv T).apply_symm_apply (ei (principalEquiv S g)))
  refine ⟨f, fun g h => ?_⟩
  rw [← principal_order, ← principal_order, hf g, hf h]
  exact he _ _

private noncomputable def downCount {S : AddSubmonoid ℕ} (g : Gaps S) : ℕ :=
  Nat.card {h : Gaps S // gapLE h g}

private noncomputable def prefixCount (S : AddSubmonoid ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter (fun a => a ∈ S)).card

private theorem downCount_eq_prefix {S : AddSubmonoid ℕ} (g : Gaps S) :
    downCount g = prefixCount S g.val := by
  classical
  let initial := (Finset.range (g.val + 1)).filter (fun a => a ∈ S)
  have hgap (a : ℕ) (ha : a ∈ initial) : g.val - a ∉ S := by
    have hp := Finset.mem_filter.mp ha
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hp.1)
    intro hg
    exact g.property (Nat.sub_add_cancel hle ▸ S.add_mem hg hp.2)
  let f : ↥initial → {h : Gaps S // gapLE h g} := fun a =>
    ⟨⟨g.val - a.val, hgap a.val a.property⟩, a.val,
      (Finset.mem_filter.mp a.property).2,
      (Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp
        (Finset.mem_filter.mp a.property).1))).symm⟩
  have hi : Function.Injective f := by
    intro a b h
    have ha := Finset.mem_range.mp (Finset.mem_filter.mp a.property).1
    have hb := Finset.mem_range.mp (Finset.mem_filter.mp b.property).1
    have he : g.val - a.val = g.val - b.val :=
      congrArg (fun x : {h : Gaps S // gapLE h g} => x.val.val) h
    exact Subtype.ext (by omega)
  have hs : Function.Surjective f := by
    intro h
    obtain ⟨a, ha, he⟩ := h.property
    have hp : a ∈ initial := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩
    exact ⟨⟨a, hp⟩, Subtype.ext (Subtype.ext (by change g.val - a = h.val.val; omega))⟩
  rw [downCount, ← Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)]
  exact Nat.card_eq_fintype_card.trans (Fintype.card_coe initial)

private theorem downCount_preserved {S T : AddSubmonoid ℕ} (f : Gaps S ≃ Gaps T)
    (hf : ∀ g h, gapLE g h ↔ gapLE (f g) (f h)) (g : Gaps S) :
    downCount g = downCount (f g) := by
  apply Nat.card_congr
  exact
    { toFun := fun h => ⟨f h.val, (hf h.val g).mp h.property⟩
      invFun := fun h => ⟨f.symm h.val, (hf (f.symm h.val) g).mpr (by simpa using h.property)⟩
      left_inv := fun h => Subtype.ext (f.symm_apply_apply h.val)
      right_inv := fun h => Subtype.ext (f.apply_symm_apply h.val) }

private theorem prefixCount_mono (S : AddSubmonoid ℕ) {m n : ℕ} (h : m ≤ n) :
    prefixCount S m ≤ prefixCount S n := by
  classical
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hmem, hS⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := Finset.mem_range.mp hmem
    omega), hS⟩

private theorem prefixCount_step (S : AddSubmonoid ℕ) (n : ℕ) (hn : n ∈ S) :
    (by classical exact ((Finset.range n).filter (fun a => a ∈ S)).card) + 1 = prefixCount S n := by
  classical
  unfold prefixCount
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hn, Finset.card_insert_of_notMem]
  exact fun h => (Nat.lt_irrefl n) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)

private theorem prefixCount_skip (S : AddSubmonoid ℕ) (n : ℕ) (hn : n ∉ S) :
    (by classical exact ((Finset.range n).filter (fun a => a ∈ S)).card) = prefixCount S n := by
  classical
  unfold prefixCount
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hn]

private theorem gapCount_initial {S T : AddSubmonoid ℕ} (f : Gaps S ≃ Gaps T)
    (hf : ∀ g h, gapLE g h ↔ gapLE (f g) (f h))
    (n : ℕ) (hne : ∀ m < n, m ∈ S ↔ m ∈ T) (hS : n ∉ S) (hT : n ∈ T) :
    False := by
  classical
  let left := (Finset.range (n + 1)).filter (fun g => g ∉ S)
  let right := (Finset.range n).filter (fun g => g ∉ T)
  have hsEq : (Finset.range n).filter (fun a => a ∈ S) =
      (Finset.range n).filter (fun a => a ∈ T) := by
    exact Finset.filter_congr fun a ha => hne a (Finset.mem_range.mp ha)
  have hrank : prefixCount S n < prefixCount T n := by
    rw [← prefixCount_skip S n hS, ← prefixCount_step T n hT, hsEq]
    omega
  have hcard : left.card = right.card + 1 := by
    have hsGap : (Finset.range n).filter (fun g => g ∉ S) = right :=
      Finset.filter_congr fun g hg => not_congr (hne g (Finset.mem_range.mp hg))
    unfold left
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hS, hsGap,
      Finset.card_insert_of_notMem]
    exact fun h => (Nat.lt_irrefl n) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  let m : ↥left → ↥right := fun g => by
    obtain ⟨hgn, hgS⟩ := Finset.mem_filter.mp g.property
    let gap : Gaps S := ⟨g.val, hgS⟩
    let image := f gap
    have hlt : image.val < n := by
      by_contra! h
      have hcoeff := downCount_preserved f hf gap
      rw [downCount_eq_prefix, downCount_eq_prefix] at hcoeff
      have hle : prefixCount S g.val ≤ prefixCount S n :=
        prefixCount_mono _ (Nat.le_of_lt_succ (Finset.mem_range.mp hgn))
      have hge := prefixCount_mono T h
      change prefixCount S g.val = prefixCount T image.val at hcoeff
      omega
    exact ⟨image.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, image.property⟩⟩
  have hm : Function.Injective m := by
    intro g h he
    let gS : Gaps S := ⟨g.val, (Finset.mem_filter.mp g.property).2⟩
    let hS' : Gaps S := ⟨h.val, (Finset.mem_filter.mp h.property).2⟩
    have himage : (f gS).val = (f hS').val :=
      congrArg (fun x : ↥right => x.val) he
    exact Subtype.ext (congrArg (fun x : Gaps S => x.val)
      (f.injective (Subtype.ext himage)))
  have hle := Fintype.card_le_of_injective m hm
  rw [Fintype.card_coe, Fintype.card_coe, hcard] at hle
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro S T _ _ hex
  classical
  obtain ⟨e, he⟩ := hex
  obtain ⟨f, hf⟩ := gap_order_equiv e he
  have hfs : ∀ g h, gapLE g h ↔ gapLE (f.symm g) (f.symm h) := by
    intro g h
    simpa using (hf (f.symm g) (f.symm h)).symm
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    constructor
    · intro hS
      by_contra hT
      exact gapCount_initial f.symm hfs n (fun a ha => (ih a ha).symm) hT hS
    · intro hT
      by_contra hS
      exact gapCount_initial f hf n ih hS hT
