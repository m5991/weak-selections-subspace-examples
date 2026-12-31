/-
Licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Mathlib

/-!
# Extension of weak selections from discrete and from countable subspaces: two examples

Let `F_2(X)` be the family of the subsets of `X` with one or two points, with the Vietoris topology. A weak selection for `X` is a
map `f : F_2(X) → X` with `f S ∈ S` for every `S`. V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2, asks:

Question 8: "Let X be a space such that for every countable discrete subspace Z ⊂ X, each weak selection for Z can be extended
to a continuous weak selection for X. Then, is it true that X is a scattered space?"
Question 9: "Let X be a countably tight space such that for every countable discrete subspace Z ⊂ X, each weak selection for Z
can be extended to a continuous weak selection for X. Then, is it true that X is discrete?"
Question 10: "Let X be a space such that for every discrete subspace Z ⊂ X, each weak selection for Z can be extended to a
continuous weak selection for X. Then what can one say about X? Does there exist a non-discrete space X with this property?"
Question 19: "Let X be a space such that for every subspace Z ⊂ X, each continuous weak selection for Z can be extended to a
continuous weak selection for X. Then what can one say about X? Does there exist a non-discrete space X with this property?"

* `question_9`, `question_10_19`, `exists_space_all_subspaces`: the natural numbers with one more point whose neighbourhoods
  are given by a free ultrafilter (`UltrafilterSpace`, on the type `Option ℕ`) form a countable Hausdorff space that is not
  discrete, in which every continuous weak selection for every subspace extends. So the answer to Question 9 is no, and the
  answer to the second parts of Questions 10 and 19 is yes.
* `question_8`: the 0-1 functions on an uncountable well-ordered set with countable initial segments, with the topology of the
  initial segments (`CylinderSpace.Pt`; not the product topology), form a Hausdorff space without isolated points in which
  every weak selection for every countable subset extends. So the answer to Question 8 is no.

The written proof is in `PROOF.md`. The first section (namespace `BingSelections`; some of its lemmas are not needed here) and
the lemmas `exists_selection_two`, `eq_of_rel`, `eta_const`, `exists_omega1` are taken from
https://github.com/m5991/weak-selections-normal-space, https://github.com/m5991/weak-selections-zfc-counterexample and
https://github.com/m5991/weak-selections-tau-cwh-counterexample (Apache License 2.0).
-/

/-! ## Definitions

The definitions of `IsSelection`, `HasSelection` and `finiteFamily` are copied unchanged from google-deepmind/formal-conjectures
(Apache License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

open TopologicalSpace Set

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def finiteFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.Nonempty ∧ s.encard ≤ n}

/-- `X` is weakly orderable: there is a linear order whose order topology is contained in the
topology of `X`. -/
def WeaklyOrderable (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ _ : LinearOrder X, t ≤ Preorder.topology X

open Topology Filter

/-- Every continuous weak selection for `Z` can be extended to a continuous weak selection
for `X`. -/
def WeakSelectionsExtend {X : Type*} [TopologicalSpace X] (Z : Set X) : Prop :=
  ∀ η, IsSelection {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} η →
    ∃ f, IsSelection (finiteFamily X 2) f ∧ ∀ S ∈ finiteFamily X 2, S ⊆ Z → f S = η S

/-- `X` is strongly zero-dimensional: if `f` is a continuous function, then the sets `{f ≤ 0}` and `{1 ≤ f}` are separated by a
clopen set. For completely regular spaces this means that the covering dimension is at most zero (with finite covers by
functionally open sets, as usual for spaces that are not normal). -/
def StronglyZeroDimensional (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → ∃ C : Set X, IsClopen C ∧ (∀ x, f x ≤ 0 → x ∈ C) ∧ ∀ x, 1 ≤ f x → x ∉ C

/-- `X` is ultranormal: any two disjoint closed sets are separated by a clopen set. -/
def Ultranormal (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ H K : Set X, IsClosed H → IsClosed K → Disjoint H K → ∃ C : Set X, IsClopen C ∧ H ⊆ C ∧ Disjoint C K

/-! ## The proof -/

namespace BingSelections

/-! ### Neighbourhoods in the hyperspace, and weak selections from relations -/

section Topology

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

/-- `A` is contained in the union of the sets `V x`, `x ∈ S`, and meets each of them. -/
def Close (V : X → Set X) (S : Finset X) (A : Set X) : Prop :=
  (A ⊆ ⋃ x ∈ S, V x) ∧ ∀ x ∈ S, (A ∩ V x).Nonempty

theorem eventually_close {V : X → Set X} {S : Finset X} (hV : ∀ x, IsOpen (V x))
    (hx : ∀ x ∈ S, x ∈ V x) : ∀ᶠ A in 𝓝 (S : Set X), Close V S A := by
  have h1 : IsOpen (⋃ x ∈ S, V x) := isOpen_biUnion fun x _ => hV x
  have h2 : (S : Set X) ⊆ ⋃ x ∈ S, V x := fun x hxS => mem_iUnion₂.2 ⟨x, hxS, hx x hxS⟩
  have h3 : ∀ᶠ A in 𝓝 (S : Set X), ∀ x ∈ S, (A ∩ V x).Nonempty := by
    rw [Finset.eventually_all]
    intro x hxS
    exact (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hV x)).mem_nhds
      ⟨x, hxS, hx x hxS⟩
  filter_upwards [h1.powerset_vietoris.mem_nhds h2, h3] with A hA hA'
  exact ⟨hA, hA'⟩

theorem exists_close {R : Finset X} {O : Set (Set X)} (hO : O ∈ 𝓝 (R : Set X)) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x ∈ R, x ∈ W x) ∧ ∀ A, Close W R A → A ∈ O := by
  obtain ⟨O', hO'O, hO', hR⟩ := mem_nhds_iff.1 hO
  obtain ⟨B, hB, hvB, hBO⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hR hO'
  obtain ⟨u, ⟨hu, huo⟩, rfl⟩ := hB
  obtain ⟨h1, h2⟩ := hvB
  refine ⟨fun x => ⋂ U ∈ {U ∈ u | x ∈ U}, U, fun x => ?_, fun x _ => ?_,
    fun A hA => hO'O (hBO ⟨?_, ?_⟩)⟩
  · exact (hu.subset (Set.sep_subset _ _)).isOpen_biInter fun U hU => huo U hU.1
  · exact mem_iInter₂.2 fun U hU => hU.2
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hA.1 hy)
    obtain ⟨U, hU, hxU⟩ := h1 (Finset.mem_coe.2 hx)
    exact ⟨U, hU, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩
  · intro U hU
    obtain ⟨x, hx, hxU⟩ := h2 U hU
    obtain ⟨y, hy, hyx⟩ := hA.2 x (Finset.mem_coe.1 hx)
    exact ⟨y, hy, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩

/-- A relation that decides every pair of different points and is stable near every such pair gives
a continuous weak selection. -/
theorem hasSelection_two [T2Space X] [Nonempty X] (R : X → X → Prop)
    (htot : ∀ p q, p ≠ q → (R p q ↔ ¬ R q p))
    (hopen : ∀ p q, p ≠ q → R p q → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V, R p' q') : HasSelection (finiteFamily X 2) := by
  classical
  -- every set in the family is `{a, b}` with `a = b` or `R a b`
  have h1 : ∀ A ∈ finiteFamily X 2, ∃ a b, A = {a, b} ∧ (a = b ∨ R a b) := by
    rintro A ⟨hne, hA⟩
    rcases hA.lt_or_eq with h | h
    · have h3 : A.encard ≤ 1 := by
        have h4 : A.Finite := Set.finite_of_encard_le_coe hA
        rw [h4.encard_eq_coe_toFinset_card] at h ⊢
        norm_cast at h ⊢
        omega
      obtain ⟨a, rfl⟩ := Set.encard_eq_one.1 (h3.antisymm (Set.one_le_encard_iff_nonempty.2 hne))
      exact ⟨a, a, by simp, Or.inl rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.1 (by simpa using h)
      by_cases hR : R a b
      · exact ⟨a, b, rfl, Or.inr hR⟩
      · exact ⟨b, a, Set.pair_comm a b, Or.inr ((htot b a hab.symm).2 hR)⟩
  have h2 : ∀ A : Set X, ∃ a, A ∈ finiteFamily X 2 → ∃ b, A = {a, b} ∧ (a = b ∨ R a b) := by
    intro A
    by_cases hA : A ∈ finiteFamily X 2
    · obtain ⟨a, b, h⟩ := h1 A hA
      exact ⟨a, fun _ => ⟨b, h⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hA⟩
  choose f hf using h2
  have hmem : ∀ A ∈ finiteFamily X 2, f A ∈ A := by
    intro A hA
    obtain ⟨b, hAb, -⟩ := hf A hA
    have h3 : f A ∈ ({f A, b} : Set X) := Set.mem_insert _ _
    rwa [← hAb] at h3
  refine ⟨f, ?_, hmem⟩
  · intro A hA
    obtain ⟨b, hAb, hab⟩ := hf A hA
    set a := f A with ha
    rw [ContinuousWithinAt, tendsto_nhds]
    intro O hO haO
    rw [← ha] at haO
    have key : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ U ⊆ O ∧
        ∀ p ∈ U, ∀ q ∈ V, p = q ∨ (¬ R q p) ∨ a = b := by
      by_cases h : a = b
      · exact ⟨O, O, hO, hO, haO, h ▸ haO, subset_rfl, fun _ _ _ _ => Or.inr (Or.inr h)⟩
      · obtain ⟨U, V, hU, hV, hpU, hqV, h3⟩ := hopen a b h (hab.resolve_left h)
        refine ⟨U ∩ O, V, hU.inter hO, hV, ⟨hpU, haO⟩, hqV, inter_subset_right, ?_⟩
        intro p hp q hq
        by_cases hpq : p = q
        · exact Or.inl hpq
        · exact Or.inr (Or.inl ((htot p q hpq).1 (h3 p hp.1 q hq)))
    obtain ⟨U, V, hU, hV, haU, hbV, hUO, h3⟩ := key
    by_cases h : a = b
    · -- a one-point set
      have hAO : (({a} : Finset X) : Set X) = A := by rw [hAb, ← h]; simp
      have h4 := eventually_close (V := fun _ => O) (S := {a}) (fun _ => hO) (by simpa using haO)
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      simpa using hA'.1 (hmem A' hA'D)
    · obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbV₀, hd⟩ := t2_separation h
      have hAO : (({a, b} : Finset X) : Set X) = A := by rw [hAb]; simp
      have h4 := eventually_close (V := fun x => if x = a then U ∩ U₀ else if x = b then V ∩ V₀
        else univ) (S := {a, b}) (fun x => by
          split_ifs
          · exact hU.inter hU₀
          · exact hV.inter hV₀
          · exact isOpen_univ) (by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp [haU, haU₀]
          · rw [Finset.mem_singleton] at hx
            subst hx
            simp [Ne.symm h, hbV, hbV₀])
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      obtain ⟨b', hb', hR'⟩ := hf A' hA'D
      set a' := f A' with ha'
      have hUV : ∀ z ∈ A', z ∈ U ∩ U₀ ∨ z ∈ V ∩ V₀ := by
        intro z hz
        have := hA'.1 hz
        simpa [Ne.symm h] using this
      have hU' : ∃ z ∈ A', z ∈ U ∩ U₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 a (by simp)
        exact ⟨z, hz, by simpa using hz'⟩
      have hV' : ∃ z ∈ A', z ∈ V ∩ V₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 b (by simp)
        exact ⟨z, hz, by simpa [Ne.symm h] using hz'⟩
      have hdis : ∀ z, z ∈ U ∩ U₀ → z ∈ V ∩ V₀ → False := fun z h1 h2 =>
        Set.disjoint_left.1 hd h1.2 h2.2
      rcases hUV a' (hmem A' hA'D) with h5 | h5
      · exact hUO h5.1
      · exfalso
        obtain ⟨z, hz, hzU⟩ := hU'
        rw [hb'] at hz
        rcases hz with rfl | hz
        · exact hdis _ hzU h5
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have hne : a' ≠ z := by rintro h6; exact hdis z hzU (h6 ▸ h5)
          rcases h3 z hzU.1 a' h5.1 with h6 | h6 | h6
          · exact hne h6.symm
          · exact h6 (hR'.resolve_left hne)
          · exact h h6

end Topology

section Separate

variable {X : Type*} [TopologicalSpace X]

theorem weaklyOrderable_of_injective {h : X → ℝ} (hc : Continuous h) (hi : Function.Injective h) :
    WeaklyOrderable X := by
  refine ⟨LinearOrder.lift' h hi, ?_⟩
  refine le_generateFrom ?_
  rintro s ⟨a, rfl | rfl⟩
  · exact isOpen_Ioi.preimage hc
  · exact isOpen_Iio.preimage hc

theorem lt_separated {Y : Type*} [LinearOrder Y] {a b : Y} (h : a < b) :
    ∃ U V : Set Y, @IsOpen Y (Preorder.topology Y) U ∧ @IsOpen Y (Preorder.topology Y) V ∧
      a ∈ U ∧ b ∈ V ∧ ∀ a' ∈ U, ∀ b' ∈ V, a' < b' := by
  let := Preorder.topology Y
  have : OrderTopology Y := ⟨rfl⟩
  exact order_separated h

theorem hasSelection_of_weaklyOrderable [T2Space X] [Nonempty X] (h : WeaklyOrderable X) :
    HasSelection (finiteFamily X 2) := by
  obtain ⟨o, ho⟩ := h
  refine hasSelection_two (fun p q => p < q) (fun p q hpq => ?_) (fun p q _ h => ?_)
  · exact ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) hpq⟩
  · obtain ⟨U, V, hU, hV, hp, hq, h1⟩ := lt_separated h
    exact ⟨U, V, ho U hU, ho V hV, hp, hq, h1⟩

end Separate

/-! ### Selections for discrete sets, and extensions -/

section Extend

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

omit [TopologicalSpace X] in
theorem finite_of_mem {n : ℕ} {S : Set X} (h : S ∈ finiteFamily X n) : S.Finite :=
  Set.finite_of_encard_le_coe h.2

/-- Every selection for the small subsets of a discrete set is continuous. -/
theorem isSelection_of_discrete {Z : Set X} [DiscreteTopology Z] {n : ℕ} {η : Set X → X}
    (h : ∀ S ∈ finiteFamily X n, S ⊆ Z → η S ∈ S) :
    IsSelection {S | S ∈ finiteFamily X n ∧ S ⊆ Z} η := by
  refine ⟨?_, fun S hS => h S hS.1 hS.2⟩
  have h1 : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (x ∈ Z → V ∩ Z ⊆ {x}) := by
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨V, hV, h2⟩ := isOpen_induced_iff.1 (isOpen_discrete ({⟨x, hx⟩} : Set Z))
      refine ⟨V, hV, ?_, fun _ y hy => ?_⟩
      · have : (⟨x, hx⟩ : Z) ∈ Subtype.val ⁻¹' V := by rw [h2]; rfl
        exact this
      · have : (⟨y, hy.2⟩ : Z) ∈ Subtype.val ⁻¹' V := hy.1
        rw [h2] at this
        exact congrArg Subtype.val this
    · exact ⟨Set.univ, isOpen_univ, trivial, fun h => absurd h hx⟩
  choose V hV hxV hVZ using h1
  rintro S ⟨hS, hSZ⟩
  obtain ⟨T, rfl⟩ := (finite_of_mem hS).exists_finset_coe
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [eventually_close (S := T) hV fun x _ => hxV x] with A hA hAZ
  congr 1
  refine Set.Subset.antisymm (fun x hx => ?_) fun y hy => ?_
  · obtain ⟨y, hy, h3⟩ := hA.2 x hx
    have h4 : y = x := hVZ x (hSZ hx) ⟨h3, hAZ.2 hy⟩
    exact h4 ▸ hy
  · obtain ⟨x, hx, h3⟩ := mem_iUnion₂.1 (hA.1 hy)
    have h4 : y = x := hVZ x (hSZ hx) ⟨h3, hAZ.2 hy⟩
    exact h4 ▸ hx

omit [TopologicalSpace X] in
theorem pair_mem (x b : X) : ({x, b} : Set X) ∈ finiteFamily X 2 :=
  ⟨⟨x, Or.inl rfl⟩, (Set.encard_insert_le ({b} : Set X) x).trans (by
    rw [Set.encard_singleton]; norm_num)⟩

end Extend

/-- A continuous weak selection chooses `u n` from `{u n, v n}` for large `n`, if it chooses the limit of the `u n` from the pair of
the two limits. -/
theorem eventually_chosen {X : Type*} [TopologicalSpace X] [T2Space X] {f : Set X → X} (hf : IsSelection (finiteFamily X 2) f)
    {a b : X} (hab : a ≠ b) (h : f {a, b} = a) {u v : ℕ → X} (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    ∀ᶠ n in atTop, f {u n, v n} = u n ∧ u n ≠ v n := by
  classical
  let := TopologicalSpace.vietoris X
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
  have h1 : ∀ᶠ B in 𝓝 ((({a, b} : Finset X)) : Set X), B ∈ finiteFamily X 2 → f B ∈ U := by
    have h2 := hf.1 _ (pair_mem a b)
    have h3 := h2 (hU.mem_nhds (h.symm ▸ haU))
    rw [Filter.mem_map, mem_nhdsWithin_iff_eventually] at h3
    simpa using h3
  obtain ⟨W, hW, hxW, h2⟩ := exists_close h1
  filter_upwards [hu ((hW a).mem_nhds (hxW a (by simp))), hv ((hW b).mem_nhds (hxW b (by simp))), hv (hV.mem_nhds hbV),
    hu (hU.mem_nhds haU)] with n h3 h4 h5 h6
  have h7 : f {u n, v n} ∈ U := by
    refine h2 _ ⟨?_, ?_⟩ (pair_mem _ _)
    · rintro y (rfl | rfl)
      · exact mem_iUnion₂.2 ⟨a, by simp, h3⟩
      · exact mem_iUnion₂.2 ⟨b, by simp, h4⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨u n, Or.inl rfl, h3⟩
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact ⟨v n, Or.inr rfl, h4⟩
  have h8 : ∀ y, y ∈ U → y ∉ V := fun y hy hy' => Set.disjoint_left.1 hUV hy hy'
  refine ⟨?_, fun h9 => h8 _ h6 (h9 ▸ h5)⟩
  rcases hf.2 _ (pair_mem (u n) (v n)) with h9 | h9
  · exact h9
  · exact (h8 _ h7 (h9.symm ▸ h5)).elim


end BingSelections

/-! # Weak selections from relations (tools)

`exists_selection_two`, `eq_of_rel`, `pair_subset`, `eta_const` are copied from the file `QzC.lean` of the tournament space. -/

open TopologicalSpace Set Topology Filter

namespace UltrafilterSpace

open BingSelections

section Selection

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

/-- A relation that decides every pair of different points and is stable near every such pair gives a continuous weak selection
`f` with `f {p, q} = p` whenever `R p q` (a version of `BingSelections.hasSelection_two` that returns the function). -/
theorem exists_selection_two [T2Space X] [Nonempty X] (R : X → X → Prop)
    (htot : ∀ p q, p ≠ q → (R p q ↔ ¬ R q p))
    (hopen : ∀ p q, p ≠ q → R p q → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V, R p' q') :
    ∃ f, IsSelection (finiteFamily X 2) f ∧ ∀ p q, p ≠ q → R p q → f {p, q} = p := by
  classical
  -- every set in the family is `{a, b}` with `a = b` or `R a b`
  have h1 : ∀ A ∈ finiteFamily X 2, ∃ a b, A = {a, b} ∧ (a = b ∨ R a b) := by
    rintro A ⟨hne, hA⟩
    rcases hA.lt_or_eq with h | h
    · have h3 : A.encard ≤ 1 := by
        have h4 : A.Finite := Set.finite_of_encard_le_coe hA
        rw [h4.encard_eq_coe_toFinset_card] at h ⊢
        norm_cast at h ⊢
        omega
      obtain ⟨a, rfl⟩ := Set.encard_eq_one.1 (h3.antisymm (Set.one_le_encard_iff_nonempty.2 hne))
      exact ⟨a, a, by simp, Or.inl rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.1 (by simpa using h)
      by_cases hR : R a b
      · exact ⟨a, b, rfl, Or.inr hR⟩
      · exact ⟨b, a, Set.pair_comm a b, Or.inr ((htot b a hab.symm).2 hR)⟩
  have h2 : ∀ A : Set X, ∃ a, A ∈ finiteFamily X 2 → ∃ b, A = {a, b} ∧ (a = b ∨ R a b) := by
    intro A
    by_cases hA : A ∈ finiteFamily X 2
    · obtain ⟨a, b, h⟩ := h1 A hA
      exact ⟨a, fun _ => ⟨b, h⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hA⟩
  choose f hf using h2
  have hmem : ∀ A ∈ finiteFamily X 2, f A ∈ A := by
    intro A hA
    obtain ⟨b, hAb, -⟩ := hf A hA
    have h3 : f A ∈ ({f A, b} : Set X) := Set.mem_insert _ _
    rwa [← hAb] at h3
  refine ⟨f, ⟨?_, hmem⟩, ?_⟩
  · intro A hA
    obtain ⟨b, hAb, hab⟩ := hf A hA
    set a := f A with ha
    rw [ContinuousWithinAt, tendsto_nhds]
    intro O hO haO
    rw [← ha] at haO
    have key : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ U ⊆ O ∧
        ∀ p ∈ U, ∀ q ∈ V, p = q ∨ (¬ R q p) ∨ a = b := by
      by_cases h : a = b
      · exact ⟨O, O, hO, hO, haO, h ▸ haO, subset_rfl, fun _ _ _ _ => Or.inr (Or.inr h)⟩
      · obtain ⟨U, V, hU, hV, hpU, hqV, h3⟩ := hopen a b h (hab.resolve_left h)
        refine ⟨U ∩ O, V, hU.inter hO, hV, ⟨hpU, haO⟩, hqV, inter_subset_right, ?_⟩
        intro p hp q hq
        by_cases hpq : p = q
        · exact Or.inl hpq
        · exact Or.inr (Or.inl ((htot p q hpq).1 (h3 p hp.1 q hq)))
    obtain ⟨U, V, hU, hV, haU, hbV, hUO, h3⟩ := key
    by_cases h : a = b
    · -- a one-point set
      have hAO : (({a} : Finset X) : Set X) = A := by rw [hAb, ← h]; simp
      have h4 := eventually_close (V := fun _ => O) (S := {a}) (fun _ => hO) (by simpa using haO)
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      simpa using hA'.1 (hmem A' hA'D)
    · obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbV₀, hd⟩ := t2_separation h
      have hAO : (({a, b} : Finset X) : Set X) = A := by rw [hAb]; simp
      have h4 := eventually_close (V := fun x => if x = a then U ∩ U₀ else if x = b then V ∩ V₀
        else univ) (S := {a, b}) (fun x => by
          split_ifs
          · exact hU.inter hU₀
          · exact hV.inter hV₀
          · exact isOpen_univ) (by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp [haU, haU₀]
          · rw [Finset.mem_singleton] at hx
            subst hx
            simp [Ne.symm h, hbV, hbV₀])
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      obtain ⟨b', hb', hR'⟩ := hf A' hA'D
      set a' := f A' with ha'
      have hUV : ∀ z ∈ A', z ∈ U ∩ U₀ ∨ z ∈ V ∩ V₀ := by
        intro z hz
        have := hA'.1 hz
        simpa [Ne.symm h] using this
      have hU' : ∃ z ∈ A', z ∈ U ∩ U₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 a (by simp)
        exact ⟨z, hz, by simpa using hz'⟩
      have hV' : ∃ z ∈ A', z ∈ V ∩ V₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 b (by simp)
        exact ⟨z, hz, by simpa [Ne.symm h] using hz'⟩
      have hdis : ∀ z, z ∈ U ∩ U₀ → z ∈ V ∩ V₀ → False := fun z h1 h2 =>
        Set.disjoint_left.1 hd h1.2 h2.2
      rcases hUV a' (hmem A' hA'D) with h5 | h5
      · exact hUO h5.1
      · exfalso
        obtain ⟨z, hz, hzU⟩ := hU'
        rw [hb'] at hz
        rcases hz with rfl | hz
        · exact hdis _ hzU h5
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have hne : a' ≠ z := by rintro h6; exact hdis z hzU (h6 ▸ h5)
          rcases h3 z hzU.1 a' h5.1 with h6 | h6 | h6
          · exact hne h6.symm
          · exact h6 (hR'.resolve_left hne)
          · exact h h6
  · intro p q hpq hR
    obtain ⟨b, hAb, hab⟩ := hf {p, q} (pair_mem p q)
    by_contra hne
    have h3 : f {p, q} = q := by
      rcases hmem _ (pair_mem p q) with h | h
      · exact absurd h hne
      · exact h
    have h4 : p ∈ ({f {p, q}, b} : Set X) := by rw [← hAb]; exact Or.inl rfl
    have h5 : p = b := by
      rcases h4 with h | h
      · exact absurd (h.trans h3) hpq
      · exact h
    rw [h3, ← h5] at hab
    rcases hab with h | h
    · exact hpq h.symm
    · exact (htot p q hpq).1 hR h

omit [TopologicalSpace X] in
/-- A selection that follows a relation `R` agrees with a selection `η` on the subsets of `Z`, if `R` contains the relation
of `η` on `Z`. -/
theorem eq_of_rel {Z : Set X} {R : X → X → Prop} {f η : Set X → X}
    (hf : ∀ S ∈ finiteFamily X 2, f S ∈ S) (hfR : ∀ p q, p ≠ q → R p q → f {p, q} = p)
    (hη : ∀ S ∈ finiteFamily X 2, S ⊆ Z → η S ∈ S)
    (hR : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → η {p, q} = p → R p q) :
    ∀ S ∈ finiteFamily X 2, S ⊆ Z → f S = η S := by
  intro S hS hSZ
  by_contra hne
  have h1 := hf S hS
  have h2 := hη S hS hSZ
  have h3 : ({η S, f S} : Set X) = S := by
    refine (Set.toFinite _).eq_of_subset_of_encard_le ?_ ?_
    · rintro z (rfl | rfl)
      · exact h2
      · exact h1
    · rw [Set.encard_pair (Ne.symm hne)]
      exact hS.2
  have h4 : η {η S, f S} = η S := by rw [h3]
  have h5 := hfR _ _ (Ne.symm hne) (hR _ (hSZ h2) _ (hSZ h1) (Ne.symm hne) h4)
  rw [h3] at h5
  exact hne h5


omit [TopologicalSpace X] in
theorem pair_subset {Z : Set X} {p q : X} (hp : p ∈ Z) (hq : q ∈ Z) :
    ({p, q} : Set X) ∈ {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} :=
  ⟨pair_mem p q, by rintro z (rfl | rfl); exacts [hp, hq]⟩

/-- A continuous weak selection for `Z` that chooses `a` from `{a, b}` chooses `p` from `{p, q}` for `p` near `a`, `q` near `b`. -/
theorem eta_const [T2Space X] {Z : Set X} {η : Set X → X} (hη : IsSelection {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} η)
    {a b : X} (ha : a ∈ Z) (hb : b ∈ Z) (hab : a ≠ b) (h : η {a, b} = a) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V ∧
      ∀ p ∈ U, ∀ q ∈ V, p ∈ Z → q ∈ Z → η {p, q} = p := by
  classical
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
  have h1 : ∀ᶠ B in 𝓝 ((({a, b} : Finset X)) : Set X), B ∈ {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} → η B ∈ U := by
    have h2 := hη.1 _ (pair_subset ha hb)
    have h3 := h2 (hU.mem_nhds (h.symm ▸ haU))
    rw [Filter.mem_map, mem_nhdsWithin_iff_eventually] at h3
    simpa using h3
  obtain ⟨W, hW, hxW, h2⟩ := exists_close h1
  refine ⟨W a ∩ U, W b ∩ V, (hW a).inter hU, (hW b).inter hV, ⟨hxW a (by simp), haU⟩, ⟨hxW b (by simp), hbV⟩,
    hUV.mono inter_subset_right inter_subset_right, ?_⟩
  intro p hp q hq hpZ hqZ
  have h7 : η {p, q} ∈ U := by
    refine h2 _ ⟨?_, ?_⟩ (pair_subset hpZ hqZ)
    · rintro y (rfl | rfl)
      · exact mem_iUnion₂.2 ⟨a, by simp, hp.1⟩
      · exact mem_iUnion₂.2 ⟨b, by simp, hq.1⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨p, Or.inl rfl, hp.1⟩
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact ⟨q, Or.inr rfl, hq.1⟩
  rcases hη.2 _ (pair_subset hpZ hqZ) with h9 | h9
  · exact h9
  · exact (Set.disjoint_left.1 hUV h7 (h9.symm ▸ hq.2)).elim

end Selection

end UltrafilterSpace

/-! # The space of a free ultrafilter on `ℕ`

Points `Option ℕ`; the points `some n` are isolated, the neighbourhoods of `none` are the sets `{none} ∪ some '' A` with `A` in the
free ultrafilter `hyperfilter ℕ`. Every continuous weak selection for a subspace extends to the space. -/

open TopologicalSpace Set Topology Filter

namespace UltrafilterSpace

open BingSelections

/-- The trace on `ℕ` of a set of points. -/
def tr (U : Set (Option ℕ)) : Set ℕ := {n | some n ∈ U}

/-- The topology: a set containing `none` is open if its trace belongs to the free ultrafilter. -/
instance topology : TopologicalSpace (Option ℕ) where
  IsOpen U := none ∈ U → tr U ∈ hyperfilter ℕ
  isOpen_univ := fun _ => univ_mem
  isOpen_inter := fun U V hU hV h => inter_mem (hU h.1) (hV h.2)
  isOpen_sUnion := by
    rintro s hs ⟨t, ht, h⟩
    exact mem_of_superset (hs t ht h) fun n hn => ⟨t, ht, hn⟩

theorem isOpen_iff {U : Set (Option ℕ)} : IsOpen U ↔ (none ∈ U → tr U ∈ hyperfilter ℕ) := Iff.rfl

theorem isOpen_some (n : ℕ) : IsOpen ({some n} : Set (Option ℕ)) := fun h => by simp at h

/-- The basic neighbourhood of `none` given by a set of the ultrafilter. -/
def nb (S : Set ℕ) : Set (Option ℕ) := {x | ∀ n, x = some n → n ∈ S}

theorem isOpen_nb {S : Set ℕ} (hS : S ∈ hyperfilter ℕ) : IsOpen (nb S) :=
  fun _ => mem_of_superset hS fun n hn m hm => by cases hm; exact hn

theorem none_mem_nb (S : Set ℕ) : none ∈ nb S := fun n hn => by cases hn

theorem some_mem_nb {S : Set ℕ} {n : ℕ} : some n ∈ nb S ↔ n ∈ S :=
  ⟨fun h => h n rfl, fun h m hm => by cases hm; exact h⟩

theorem compl_singleton_mem (d : ℕ) : ({d}ᶜ : Set ℕ) ∈ hyperfilter ℕ :=
  mem_hyperfilter_of_finite_compl (by simp)

theorem not_mem_of_compl_mem {S : Set ℕ} (h : Sᶜ ∈ hyperfilter ℕ) : S ∉ hyperfilter ℕ := fun h' => by
  obtain ⟨n, hn, hn'⟩ := Filter.nonempty_of_mem (inter_mem h h')
  exact hn hn'

instance : T2Space (Option ℕ) := by
  refine ⟨fun x y hxy => ?_⟩
  have key : ∀ d : ℕ, ∃ u v : Set (Option ℕ), IsOpen u ∧ IsOpen v ∧ none ∈ u ∧ some d ∈ v ∧ Disjoint u v := fun d =>
    ⟨nb {d}ᶜ, {some d}, isOpen_nb (compl_singleton_mem d), isOpen_some d, none_mem_nb _, rfl,
      Set.disjoint_left.2 fun x hx hx' => hx d hx' rfl⟩
  rcases x with _ | m <;> rcases y with _ | n
  · exact absurd rfl hxy
  · exact key n
  · obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := key m
    exact ⟨v, u, hv, hu, h2, h1, h3.symm⟩
  · exact ⟨{some m}, {some n}, isOpen_some m, isOpen_some n, rfl, rfl,
      Set.disjoint_left.2 fun x hx hx' => hxy (hx.symm.trans hx')⟩

theorem not_discrete : ¬ DiscreteTopology (Option ℕ) := fun h => by
  have h1 : tr ({none} : Set (Option ℕ)) ∈ hyperfilter ℕ := isOpen_iff.1 (isOpen_discrete _) rfl
  obtain ⟨n, hn⟩ := Filter.nonempty_of_mem h1
  simp [tr] at hn

/-! ### The tournament on `ℕ` and the relation on the space -/

/-- `none` is in `Z` and the selection `η` chooses it from `{none, some d}`. -/
def P (Z : Set (Option ℕ)) (η : Set (Option ℕ) → Option ℕ) (d : ℕ) : Prop := none ∈ Z ∧ η {none, some d} = none

open Classical in
/-- The tournament on `ℕ`: that of `η` on the trace of `Z`; a point outside the trace behaves like `none` against the trace;
the points outside the trace are ordered by `<`. -/
def T (Z : Set (Option ℕ)) (η : Set (Option ℕ) → Option ℕ) (m n : ℕ) : Prop :=
  if m ∈ tr Z ∧ n ∈ tr Z then η {some m, some n} = some m else if m ∈ tr Z then ¬ P Z η m else if n ∈ tr Z then P Z η n
  else m < n

/-- The relation on the space: `none` precedes `some d` if the set of the `n` that precede `d` is in the ultrafilter. -/
def R (Z : Set (Option ℕ)) (η : Set (Option ℕ) → Option ℕ) : Option ℕ → Option ℕ → Prop
  | none, some d => {n | T Z η n d} ∈ hyperfilter ℕ
  | some d, none => {n | T Z η n d} ∉ hyperfilter ℕ
  | some m, some n => T Z η m n
  | none, none => False

variable {Z : Set (Option ℕ)} {η : Set (Option ℕ) → Option ℕ}

theorem T_tot (hη : ∀ S ∈ finiteFamily (Option ℕ) 2, S ⊆ Z → η S ∈ S) {m n : ℕ} (hmn : m ≠ n) :
    T Z η m n ↔ ¬ T Z η n m := by
  by_cases hm : m ∈ tr Z <;> by_cases hn : n ∈ tr Z
  · simp only [T, hm, hn, and_self, ite_true]
    have h1 := hη _ (pair_mem (some m) (some n)) (by rintro z (rfl | rfl); exacts [hm, hn])
    rw [Set.pair_comm (some n) (some m)]
    constructor
    · intro h2 h3
      exact hmn (Option.some_injective _ (h2.symm.trans h3))
    · intro h2
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 h2
  · simp [T, hm, hn]
  · simp [T, hm, hn]
  · simp only [T, hm, hn, and_self, ite_false]
    omega

theorem R_tot (hη : ∀ S ∈ finiteFamily (Option ℕ) 2, S ⊆ Z → η S ∈ S) (p q : Option ℕ) (hpq : p ≠ q) :
    R Z η p q ↔ ¬ R Z η q p := by
  rcases p with _ | m <;> rcases q with _ | n
  · exact absurd rfl hpq
  · exact not_not.symm
  · exact Iff.rfl
  · exact T_tot hη fun h => hpq (congrArg some h)

theorem R_open (hη : ∀ S ∈ finiteFamily (Option ℕ) 2, S ⊆ Z → η S ∈ S) (p q : Option ℕ) (hpq : p ≠ q) (h : R Z η p q) :
    ∃ U V : Set (Option ℕ), IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ ∀ p' ∈ U, ∀ q' ∈ V, R Z η p' q' := by
  rcases p with _ | m <;> rcases q with _ | n
  · exact absurd rfl hpq
  · refine ⟨nb {k | T Z η k n}, {some n}, isOpen_nb h, isOpen_some n, none_mem_nb _, rfl, ?_⟩
    rintro p' hp' q' rfl
    rcases p' with _ | k
    · exact h
    · exact some_mem_nb.1 hp'
  · have h1 : {k | T Z η k m}ᶜ ∩ {m}ᶜ ∈ hyperfilter ℕ :=
      inter_mem ((Ultrafilter.mem_or_compl_mem _ _).resolve_left h) (compl_singleton_mem m)
    refine ⟨{some m}, nb ({k | T Z η k m}ᶜ ∩ {m}ᶜ), isOpen_some m, isOpen_nb h1, rfl, none_mem_nb _, ?_⟩
    rintro p' rfl q' hq'
    rcases q' with _ | k
    · exact h
    · have h2 := some_mem_nb.1 hq'
      exact (T_tot hη (Ne.symm h2.2)).2 h2.1
  · exact ⟨{some m}, {some n}, isOpen_some m, isOpen_some n, rfl, rfl, by rintro p' rfl q' rfl; exact h⟩

/-- The main point: if `none` and `some d` are in `Z`, the relation agrees with the continuous weak selection `η` on them. -/
theorem key (hη : IsSelection {S | S ∈ finiteFamily (Option ℕ) 2 ∧ S ⊆ Z} η) {d : ℕ} (h0 : none ∈ Z) (hd : some d ∈ Z) :
    {n | T Z η n d} ∈ hyperfilter ℕ ↔ η {none, some d} = none := by
  have hmem := hη.2 _ (pair_subset h0 hd)
  have hne : (none : Option ℕ) ≠ some d := by simp
  by_cases hA : tr Z ∈ hyperfilter ℕ
  · constructor
    · intro h
      by_contra h1
      have h2 : η {some d, none} = some d := by rw [Set.pair_comm]; exact hmem.resolve_left h1
      obtain ⟨U, V, hU, hV, hdU, h0V, -, h3⟩ := eta_const hη hd h0 hne.symm h2
      obtain ⟨n, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := Filter.nonempty_of_mem
        (inter_mem (inter_mem (inter_mem (isOpen_iff.1 hV h0V) hA) (compl_singleton_mem d)) h)
      have h4 := h3 _ hdU _ hn1 hd hn2
      have h5 : η {some n, some d} = some n := by simpa [T, show n ∈ tr Z from hn2, show d ∈ tr Z from hd] using hn4
      rw [Set.pair_comm] at h5
      exact hn3 (Option.some_injective _ (h5.symm.trans h4))
    · intro h
      obtain ⟨U, V, hU, hV, h0U, hdV, -, h3⟩ := eta_const hη h0 hd hne h
      refine mem_of_superset (inter_mem (isOpen_iff.1 hU h0U) hA) ?_
      rintro n ⟨hn1, hn2⟩
      simpa [T, show n ∈ tr Z from hn2, show d ∈ tr Z from hd] using h3 _ hn1 _ hdV hn2 hd
  · have hL := (Ultrafilter.mem_or_compl_mem _ _).resolve_left hA
    have h1 : ∀ n ∈ (tr Z)ᶜ, (T Z η n d ↔ η {none, some d} = none) := by
      intro n hn
      simp [T, show n ∉ tr Z from hn, show d ∈ tr Z from hd, P, h0]
    constructor
    · intro h
      obtain ⟨n, hn1, hn2⟩ := Filter.nonempty_of_mem (inter_mem hL h)
      exact (h1 n hn1).1 hn2
    · intro h
      exact mem_of_superset hL fun n hn => (h1 n hn).2 h

end UltrafilterSpace

/-! # Questions 9, 10 and 19

In the space of a free ultrafilter on `ℕ` every continuous weak selection for a subspace extends to the space. -/

open TopologicalSpace Set Topology Filter

namespace UltrafilterSpace

open BingSelections

/-- Every continuous weak selection for a subspace `Z` of the ultrafilter space extends to the space. -/
theorem weakSelectionsExtend (Z : Set (Option ℕ)) : WeakSelectionsExtend Z := by
  intro η hη
  have hm : ∀ S ∈ finiteFamily (Option ℕ) 2, S ⊆ Z → η S ∈ S := fun S hS hSZ => hη.2 S ⟨hS, hSZ⟩
  obtain ⟨f, hf, hfR⟩ := exists_selection_two (R Z η) (R_tot hm) (R_open hm)
  refine ⟨f, hf, eq_of_rel hf.2 hfR hm ?_⟩
  intro p hp q hq hpq h
  rcases p with _ | m <;> rcases q with _ | n
  · exact absurd rfl hpq
  · exact (key hη hp hq).2 h
  · intro hS
    have h1 := (key hη hq hp).1 hS
    rw [Set.pair_comm] at h
    exact absurd (h.symm.trans h1) (by simp)
  · show T Z η m n
    simpa [T, show m ∈ tr Z from hp, show n ∈ tr Z from hq] using h

end UltrafilterSpace

open UltrafilterSpace

/-- X is countably tight: a point of the closure of A is in the closure of a countable subset of A. -/
def CountablyTight (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (A : Set X) (p : X), p ∈ closure A → ∃ Z ⊆ A, Z.Countable ∧ p ∈ closure Z

/-- There is a countably infinite Hausdorff space that is not discrete, such that every continuous weak selection for a subspace
extends to the space (the space of a free ultrafilter on `ℕ`). -/
theorem exists_space_all_subspaces : ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ Infinite X ∧ Countable X ∧
    ¬ DiscreteTopology X ∧ ∀ Z : Set X, WeakSelectionsExtend Z :=
  ⟨Option ℕ, topology, inferInstance, inferInstance, inferInstance, not_discrete, weakSelectionsExtend⟩

/-- Question 9 has a negative answer: a countably tight Hausdorff space in which the continuous weak selections for countable
discrete subspaces extend need not be discrete. -/
theorem question_9 : ¬ ∀ (X : Type) [TopologicalSpace X] [T2Space X], CountablyTight X →
    (∀ Z : Set X, Z.Countable → DiscreteTopology Z → WeakSelectionsExtend Z) → DiscreteTopology X := fun h =>
  not_discrete (h (Option ℕ) (fun A _ hp => ⟨A, subset_rfl, A.to_countable, hp⟩) fun Z _ _ => weakSelectionsExtend Z)

/-- Questions 10 and 19: there is an infinite Hausdorff space that is not discrete, such that the continuous weak selections for
discrete subspaces, and for all subspaces, extend to the space. -/
theorem question_10_19 : ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ Infinite X ∧ ¬ DiscreteTopology X ∧
    (∀ Z : Set X, DiscreteTopology Z → WeakSelectionsExtend Z) ∧ ∀ Z : Set X, WeakSelectionsExtend Z :=
  ⟨Option ℕ, topology, inferInstance, inferInstance, not_discrete, fun Z _ => weakSelectionsExtend Z, weakSelectionsExtend⟩

#print axioms exists_space_all_subspaces
#print axioms question_9
#print axioms question_10_19

/-! ## A Hausdorff space without isolated points in which every weak selection for a countable set extends

Part A: continuous weak selections from relations (general lemmas, copied from the earlier formalisations), and the index set:
an uncountable well-ordered set in which every countable subset is bounded. -/

open TopologicalSpace Set Topology Filter

namespace CylinderSpace

open BingSelections

section Selection

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

/-- A relation that decides every pair of different points and is stable near every such pair gives a continuous weak selection
`f` with `f {p, q} = p` whenever `R p q` (a version of `BingSelections.hasSelection_two` that returns the function). -/
theorem exists_selection_two [T2Space X] [Nonempty X] (R : X → X → Prop)
    (htot : ∀ p q, p ≠ q → (R p q ↔ ¬ R q p))
    (hopen : ∀ p q, p ≠ q → R p q → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V, R p' q') :
    ∃ f, IsSelection (finiteFamily X 2) f ∧ ∀ p q, p ≠ q → R p q → f {p, q} = p := by
  classical
  -- every set in the family is `{a, b}` with `a = b` or `R a b`
  have h1 : ∀ A ∈ finiteFamily X 2, ∃ a b, A = {a, b} ∧ (a = b ∨ R a b) := by
    rintro A ⟨hne, hA⟩
    rcases hA.lt_or_eq with h | h
    · have h3 : A.encard ≤ 1 := by
        have h4 : A.Finite := Set.finite_of_encard_le_coe hA
        rw [h4.encard_eq_coe_toFinset_card] at h ⊢
        norm_cast at h ⊢
        omega
      obtain ⟨a, rfl⟩ := Set.encard_eq_one.1 (h3.antisymm (Set.one_le_encard_iff_nonempty.2 hne))
      exact ⟨a, a, by simp, Or.inl rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.1 (by simpa using h)
      by_cases hR : R a b
      · exact ⟨a, b, rfl, Or.inr hR⟩
      · exact ⟨b, a, Set.pair_comm a b, Or.inr ((htot b a hab.symm).2 hR)⟩
  have h2 : ∀ A : Set X, ∃ a, A ∈ finiteFamily X 2 → ∃ b, A = {a, b} ∧ (a = b ∨ R a b) := by
    intro A
    by_cases hA : A ∈ finiteFamily X 2
    · obtain ⟨a, b, h⟩ := h1 A hA
      exact ⟨a, fun _ => ⟨b, h⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hA⟩
  choose f hf using h2
  have hmem : ∀ A ∈ finiteFamily X 2, f A ∈ A := by
    intro A hA
    obtain ⟨b, hAb, -⟩ := hf A hA
    have h3 : f A ∈ ({f A, b} : Set X) := Set.mem_insert _ _
    rwa [← hAb] at h3
  refine ⟨f, ⟨?_, hmem⟩, ?_⟩
  · intro A hA
    obtain ⟨b, hAb, hab⟩ := hf A hA
    set a := f A with ha
    rw [ContinuousWithinAt, tendsto_nhds]
    intro O hO haO
    rw [← ha] at haO
    have key : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ U ⊆ O ∧
        ∀ p ∈ U, ∀ q ∈ V, p = q ∨ (¬ R q p) ∨ a = b := by
      by_cases h : a = b
      · exact ⟨O, O, hO, hO, haO, h ▸ haO, subset_rfl, fun _ _ _ _ => Or.inr (Or.inr h)⟩
      · obtain ⟨U, V, hU, hV, hpU, hqV, h3⟩ := hopen a b h (hab.resolve_left h)
        refine ⟨U ∩ O, V, hU.inter hO, hV, ⟨hpU, haO⟩, hqV, inter_subset_right, ?_⟩
        intro p hp q hq
        by_cases hpq : p = q
        · exact Or.inl hpq
        · exact Or.inr (Or.inl ((htot p q hpq).1 (h3 p hp.1 q hq)))
    obtain ⟨U, V, hU, hV, haU, hbV, hUO, h3⟩ := key
    by_cases h : a = b
    · -- a one-point set
      have hAO : (({a} : Finset X) : Set X) = A := by rw [hAb, ← h]; simp
      have h4 := eventually_close (V := fun _ => O) (S := {a}) (fun _ => hO) (by simpa using haO)
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      simpa using hA'.1 (hmem A' hA'D)
    · obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbV₀, hd⟩ := t2_separation h
      have hAO : (({a, b} : Finset X) : Set X) = A := by rw [hAb]; simp
      have h4 := eventually_close (V := fun x => if x = a then U ∩ U₀ else if x = b then V ∩ V₀
        else univ) (S := {a, b}) (fun x => by
          split_ifs
          · exact hU.inter hU₀
          · exact hV.inter hV₀
          · exact isOpen_univ) (by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp [haU, haU₀]
          · rw [Finset.mem_singleton] at hx
            subst hx
            simp [Ne.symm h, hbV, hbV₀])
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      obtain ⟨b', hb', hR'⟩ := hf A' hA'D
      set a' := f A' with ha'
      have hUV : ∀ z ∈ A', z ∈ U ∩ U₀ ∨ z ∈ V ∩ V₀ := by
        intro z hz
        have := hA'.1 hz
        simpa [Ne.symm h] using this
      have hU' : ∃ z ∈ A', z ∈ U ∩ U₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 a (by simp)
        exact ⟨z, hz, by simpa using hz'⟩
      have hV' : ∃ z ∈ A', z ∈ V ∩ V₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 b (by simp)
        exact ⟨z, hz, by simpa [Ne.symm h] using hz'⟩
      have hdis : ∀ z, z ∈ U ∩ U₀ → z ∈ V ∩ V₀ → False := fun z h1 h2 =>
        Set.disjoint_left.1 hd h1.2 h2.2
      rcases hUV a' (hmem A' hA'D) with h5 | h5
      · exact hUO h5.1
      · exfalso
        obtain ⟨z, hz, hzU⟩ := hU'
        rw [hb'] at hz
        rcases hz with rfl | hz
        · exact hdis _ hzU h5
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have hne : a' ≠ z := by rintro h6; exact hdis z hzU (h6 ▸ h5)
          rcases h3 z hzU.1 a' h5.1 with h6 | h6 | h6
          · exact hne h6.symm
          · exact h6 (hR'.resolve_left hne)
          · exact h h6
  · intro p q hpq hR
    obtain ⟨b, hAb, hab⟩ := hf {p, q} (pair_mem p q)
    by_contra hne
    have h3 : f {p, q} = q := by
      rcases hmem _ (pair_mem p q) with h | h
      · exact absurd h hne
      · exact h
    have h4 : p ∈ ({f {p, q}, b} : Set X) := by rw [← hAb]; exact Or.inl rfl
    have h5 : p = b := by
      rcases h4 with h | h
      · exact absurd (h.trans h3) hpq
      · exact h
    rw [h3, ← h5] at hab
    rcases hab with h | h
    · exact hpq h.symm
    · exact (htot p q hpq).1 hR h

omit [TopologicalSpace X] in
/-- A selection that follows a relation `R` agrees with a selection `η` on the subsets of `Z`, if `R` contains the relation
of `η` on `Z`. -/
theorem eq_of_rel {Z : Set X} {R : X → X → Prop} {f η : Set X → X}
    (hf : ∀ S ∈ finiteFamily X 2, f S ∈ S) (hfR : ∀ p q, p ≠ q → R p q → f {p, q} = p)
    (hη : ∀ S ∈ finiteFamily X 2, S ⊆ Z → η S ∈ S)
    (hR : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → η {p, q} = p → R p q) :
    ∀ S ∈ finiteFamily X 2, S ⊆ Z → f S = η S := by
  intro S hS hSZ
  by_contra hne
  have h1 := hf S hS
  have h2 := hη S hS hSZ
  have h3 : ({η S, f S} : Set X) = S := by
    refine (Set.toFinite _).eq_of_subset_of_encard_le ?_ ?_
    · rintro z (rfl | rfl)
      · exact h2
      · exact h1
    · rw [Set.encard_pair (Ne.symm hne)]
      exact hS.2
  have h4 : η {η S, f S} = η S := by rw [h3]
  have h5 := hfR _ _ (Ne.symm hne) (hR _ (hSZ h2) _ (hSZ h1) (Ne.symm hne) h4)
  rw [h3] at h5
  exact hne h5

end Selection

open Classical in
theorem uncountable_cantor : Uncountable (ℕ → Bool) := by
  rw [← not_countable_iff]
  intro h
  obtain ⟨f, hf⟩ := exists_injective_nat (ℕ → Bool)
  exact Function.cantor_injective (fun s : Set ℕ => f (fun n => decide (n ∈ s)))
    (fun s t hst => by
      ext n
      have := congrFun (hf hst) n
      simpa using this)

/-- An uncountable well-ordered set has an uncountable subset in which every point has only countably many predecessors. -/
theorem exists_omega1 {α : Type*} [Uncountable α] (r : α → α → Prop) (hwf : WellFounded r)
    (htrans : ∀ a b c, r a b → r b c → r a c) :
    ∃ Z1 : Set α, ¬ Z1.Countable ∧ ∀ b ∈ Z1, {a | r a b}.Countable ∧ {a | r a b} ⊆ Z1 := by
  by_cases h : ∀ b, {a | r a b}.Countable
  · exact ⟨univ, fun hc => not_countable (α := α) (countable_univ_iff.1 hc), fun b _ => ⟨h b, subset_univ _⟩⟩
  · push Not at h
    obtain ⟨b0, hb0, hmin⟩ := hwf.has_min {b | ¬ {a | r a b}.Countable} h
    refine ⟨{a | r a b0}, hb0, fun b hb => ⟨?_, fun a ha => htrans a b b0 ha hb⟩⟩
    by_contra hcon
    exact hmin b hcon hb

theorem exists_cols : ∃ Z1 : Set (ℕ → Bool), ¬ Z1.Countable ∧
    ∀ b ∈ Z1, {a | WellOrderingRel a b}.Countable ∧ {a | WellOrderingRel a b} ⊆ Z1 :=
  haveI := uncountable_cantor
  exists_omega1 WellOrderingRel (WellOrderingRel.isWellOrder.wf) (fun _ _ _ h1 h2 => _root_.trans h1 h2)

/-- The set of columns: an uncountable set of infinite 0-1 sequences, well-ordered so that every point has only countably many
predecessors. -/
noncomputable def Cols : Set (ℕ → Bool) := Classical.choose exists_cols

/-- The well-order of the columns. -/
def lt (a b : Cols) : Prop := WellOrderingRel a.1 b.1

theorem not_countable_cols : ¬ (univ : Set Cols).Countable := by
  intro h
  refine (Classical.choose_spec exists_cols).1 ?_
  have := h.image Subtype.val
  rwa [image_univ, Subtype.range_coe] at this

theorem countable_lt (b : Cols) : {a : Cols | lt a b}.Countable :=
  ((Classical.choose_spec exists_cols).2 b.1 b.2).1.preimage Subtype.val_injective

theorem lt_asymm' {a b : Cols} (h : lt a b) : ¬ lt b a := asymm_of WellOrderingRel h

theorem lt_total {a b : Cols} (h : a ≠ b) : lt a b ∨ lt b a := by
  rcases trichotomous_of WellOrderingRel a.1 b.1 with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd (Subtype.ext h1) h
  · exact Or.inr h1


theorem lt_trans' {a b c : Cols} (h1 : lt a b) (h2 : lt b c) : lt a c :=
  _root_.trans (r := WellOrderingRel) h1 h2

theorem lt_irrefl' (a : Cols) : ¬ lt a a := fun h => lt_asymm' h h

theorem lt_wf : WellFounded lt :=
  InvImage.wf (fun a : Cols => a.1) WellOrderingRel.isWellOrder.wf

/-- Every countable set of indices is bounded: it lies strictly below some index. -/
theorem exists_bound {S : Set Cols} (hS : S.Countable) : ∃ a, ∀ i ∈ S, lt i a := by
  have h1 : (S ∪ ⋃ i ∈ S, {j | lt j i}).Countable :=
    hS.union (hS.biUnion fun i _ => countable_lt i)
  have h2 : ∃ a, a ∉ S ∪ ⋃ i ∈ S, {j | lt j i} := by
    by_contra hcon
    push Not at hcon
    exact not_countable_cols (h1.mono fun a _ => hcon a)
  obtain ⟨a, ha⟩ := h2
  refine ⟨a, fun i hi => ?_⟩
  have h3 : a ≠ i := fun h => ha (Or.inl (h ▸ hi))
  rcases lt_total h3 with h | h
  · exact absurd (Or.inr (mem_iUnion₂.2 ⟨i, hi, h⟩)) ha
  · exact h

/-- Two different 0-1 functions on the index set have a first difference. -/
theorem exists_first {f g : Cols → Bool} (h : f ≠ g) : ∃ i, f i ≠ g i ∧ ∀ j, lt j i → f j = g j := by
  have h1 : ∃ i, f i ≠ g i := by
    by_contra hcon
    push Not at hcon
    exact h (funext hcon)
  obtain ⟨i, hi, hmin⟩ := lt_wf.has_min {i | f i ≠ g i} h1
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  exact hmin j hne hj

end CylinderSpace

/-! ## A Hausdorff space without isolated points in which every weak selection for a countable set extends

Part B: the space `Pt` of all 0-1 functions on the index set, with the topology generated by the cylinders over initial
segments (not the product topology). It is Hausdorff, infinite, and has no isolated point. -/

open TopologicalSpace Set Topology Filter

namespace CylinderSpace

/-- The points of the space: the 0-1 functions on the index set. -/
structure Pt where
  /-- The 0-1 function. -/
  val : Cols → Bool

theorem Pt.ext' {f g : Pt} (h : ∀ i, f.val i = g.val i) : f = g := by
  cases f; cases g; congr; exact funext h

/-- The cylinder of all points that agree with `f` strictly below `a`. -/
def cyl (f : Pt) (a : Cols) : Set Pt := {g | ∀ i, lt i a → g.val i = f.val i}

/-- The topology generated by the cylinders. This is not the product topology. -/
instance : TopologicalSpace Pt := generateFrom {U | ∃ f a, U = cyl f a}

theorem mem_cyl_self (f : Pt) (a : Cols) : f ∈ cyl f a := fun _ _ => rfl

theorem isOpen_cyl (f : Pt) (a : Cols) : IsOpen (cyl f a) := isOpen_generateFrom_of_mem ⟨f, a, rfl⟩

theorem cyl_subset {f g : Pt} {a b : Cols} (hg : g ∈ cyl f a) (hab : ¬ lt b a) : cyl g b ⊆ cyl f a := by
  intro h hh i hi
  have h1 : lt i b := by
    by_contra hcon
    by_cases hib : i = b
    · exact hab (hib ▸ hi)
    · exact hab (lt_trans' ((lt_total hib).resolve_left hcon) hi)
  rw [hh i h1, hg i hi]

theorem cyl_mono {f : Pt} {a b : Cols} (hab : lt a b) : cyl f b ⊆ cyl f a :=
  cyl_subset (mem_cyl_self f a) (lt_asymm' hab)

/-- A set is open if and only if it contains a cylinder around each of its points. -/
theorem isOpen_iff {U : Set Pt} : IsOpen U ↔ ∀ f ∈ U, ∃ a, cyl f a ⊆ U := by
  constructor
  · intro hU
    induction hU with
    | basic s hs =>
      obtain ⟨f, a, rfl⟩ := hs
      exact fun g hg => ⟨a, cyl_subset hg (lt_irrefl' a)⟩
    | univ => exact fun f _ => ⟨(exists_bound (S := ∅) countable_empty).choose, subset_univ _⟩
    | inter s t _ _ ihs iht =>
      rintro f ⟨hfs, hft⟩
      obtain ⟨a, ha⟩ := ihs f hfs
      obtain ⟨b, hb⟩ := iht f hft
      obtain ⟨c, hc⟩ := exists_bound (S := {a, b}) (by simp)
      exact ⟨c, subset_inter ((cyl_mono (hc a (by simp))).trans ha) ((cyl_mono (hc b (by simp))).trans hb)⟩
    | sUnion S _ ih =>
      rintro f ⟨s, hs, hfs⟩
      obtain ⟨a, ha⟩ := ih s hs f hfs
      exact ⟨a, ha.trans (subset_sUnion_of_mem hs)⟩
  · intro h
    have h1 : U = ⋃ f ∈ U, ⋃ a ∈ {a | cyl f a ⊆ U}, cyl f a := by
      ext g
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro hg
        obtain ⟨a, ha⟩ := h g hg
        exact ⟨g, hg, a, ha, mem_cyl_self g a⟩
      · rintro ⟨f, _, a, ha, hg⟩
        exact ha hg
    rw [h1]
    exact isOpen_biUnion fun f _ => isOpen_biUnion fun a _ => isOpen_cyl f a

instance : Nonempty Pt := ⟨⟨fun _ => false⟩⟩

/-- The space is Hausdorff. -/
instance : T2Space Pt := by
  refine ⟨fun f g hfg => ?_⟩
  have h1 : ∃ i, f.val i ≠ g.val i := by
    by_contra hcon
    push Not at hcon
    exact hfg (Pt.ext' hcon)
  obtain ⟨i, hi⟩ := h1
  obtain ⟨a, ha⟩ := exists_bound (S := {i}) (by simp)
  refine ⟨cyl f a, cyl g a, isOpen_cyl f a, isOpen_cyl g a, mem_cyl_self f a, mem_cyl_self g a, ?_⟩
  rw [Set.disjoint_left]
  intro h hf hg
  exact hi ((hf i (ha i rfl)).symm.trans (hg i (ha i rfl)))

/-- No point of the space is isolated. -/
theorem not_isOpen_singleton (f : Pt) : ¬ IsOpen ({f} : Set Pt) := by
  classical
  intro h
  obtain ⟨a, ha⟩ := isOpen_iff.1 h f rfl
  have h1 : (⟨Function.update f.val a (!f.val a)⟩ : Pt) ∈ cyl f a := by
    intro i hi
    have h2 : i ≠ a := fun h3 => lt_irrefl' a (h3 ▸ hi)
    simp [Function.update_of_ne h2]
  have h3 := congrArg (fun g : Pt => g.val a) (ha h1)
  simp at h3

/-- The space is infinite. -/
instance : Infinite Pt := by
  by_contra hcon
  rw [not_infinite_iff_finite] at hcon
  exact not_isOpen_singleton ⟨fun _ => false⟩ (isOpen_discrete _)

end CylinderSpace

/-! ## A Hausdorff space without isolated points in which every weak selection for a countable set extends

Part C: the lexicographic relation, the extension of a weak selection for a countable set, and the answer to Question 8. -/

open TopologicalSpace Set Topology Filter

namespace CylinderSpace

open BingSelections

/-- The lexicographic relation: at the first difference `p` is 0 and `q` is 1. -/
def lex (p q : Pt) : Prop := ∃ i, p.val i = false ∧ q.val i = true ∧ ∀ j, lt j i → p.val j = q.val j

theorem lex_asymm {p q : Pt} (h : lex p q) : ¬ lex q p := by
  obtain ⟨i, h1, h2, h3⟩ := h
  rintro ⟨j, h4, h5, h6⟩
  by_cases hij : i = j
  · subst hij
    rw [h1] at h5
    exact Bool.false_ne_true h5
  · rcases lt_total hij with h | h
    · have := h6 i h
      rw [h1, h2] at this
      exact Bool.false_ne_true this.symm
    · have := h3 j h
      rw [h4, h5] at this
      exact Bool.false_ne_true this.symm

/-- The lexicographic relation decides every pair of different points. -/
theorem lex_total {p q : Pt} (h : p ≠ q) : lex p q ↔ ¬ lex q p := by
  refine ⟨lex_asymm, fun h1 => ?_⟩
  have h2 : p.val ≠ q.val := fun h3 => h (Pt.ext' (congrFun h3))
  obtain ⟨i, hi, hmin⟩ := exists_first h2
  cases hp : p.val i
  · refine ⟨i, hp, ?_, hmin⟩
    rw [hp] at hi
    simpa using hi.symm
  · refine absurd ⟨i, ?_, hp, fun j hj => (hmin j hj).symm⟩ h1
    rw [hp] at hi
    simpa using hi.symm

/-- The lexicographic relation is stable on small cylinders. -/
theorem lex_stable {p q : Pt} (h : lex p q) :
    ∃ c, ∀ b, lt c b → ∀ p' ∈ cyl p b, ∀ q' ∈ cyl q b, lex p' q' := by
  obtain ⟨i, h1, h2, h3⟩ := h
  refine ⟨i, fun b hb p' hp q' hq => ⟨i, ?_, ?_, fun j hj => ?_⟩⟩
  · rw [hp i hb, h1]
  · rw [hq i hb, h2]
  · rw [hp j (lt_trans' hj hb), hq j (lt_trans' hj hb), h3 j hj]

theorem mem_cyl_symm {p q : Pt} {a : Cols} (h : p ∈ cyl q a) : q ∈ cyl p a := fun i hi => (h i hi).symm

theorem mem_cyl_trans {p q r : Pt} {a : Cols} (h1 : p ∈ cyl q a) (h2 : q ∈ cyl r a) : p ∈ cyl r a :=
  fun i hi => (h1 i hi).trans (h2 i hi)

/-- A countable set is separated at some level: different points of it lie in different cylinders over `a`. -/
theorem exists_level {Z : Set Pt} (hZ : Z.Countable) : ∃ a, ∀ z ∈ Z, ∀ w ∈ Z, w ∈ cyl z a → w = z := by
  have h1 : ∀ zw : Pt × Pt, ∃ i, zw.1 ≠ zw.2 → zw.1.val i ≠ zw.2.val i := by
    intro zw
    by_cases h : zw.1 = zw.2
    · exact ⟨(exists_bound (S := ∅) countable_empty).choose, fun h' => absurd h h'⟩
    · by_contra hcon
      push Not at hcon
      exact h (Pt.ext' fun i => (hcon i).2)
  choose d hd using h1
  obtain ⟨a, ha⟩ := exists_bound ((hZ.prod hZ).image d)
  refine ⟨a, fun z hz w hw hwz => ?_⟩
  by_contra hne
  exact hd (w, z) hne (hwz _ (ha _ ⟨(w, z), ⟨hw, hz⟩, rfl⟩))

section Extension

variable (Z : Set Pt) (a : Cols)

/-- The cylinder of `p` over `a` contains a point of `Z`. -/
def HasZ (p : Pt) : Prop := ∃ z ∈ Z, z ∈ cyl p a

open Classical in
/-- A point of `Z` in the cylinder of `p` over `a`, if there is one, and `p` otherwise. -/
noncomputable def rep (p : Pt) : Pt := if h : HasZ Z a p then h.choose else p

variable {Z a}

theorem rep_mem {p : Pt} (h : HasZ Z a p) : rep Z a p ∈ Z := by
  simp only [rep, h, ↓reduceDIte]
  exact h.choose_spec.1

theorem rep_mem_cyl (p : Pt) : rep Z a p ∈ cyl p a := by
  by_cases h : HasZ Z a p
  · simp only [rep, h, ↓reduceDIte]
    exact h.choose_spec.2
  · simp only [rep, h, ↓reduceDIte]
    exact mem_cyl_self p a

theorem hasZ_congr {p p' : Pt} (hp : p' ∈ cyl p a) (h : HasZ Z a p) : HasZ Z a p' := by
  obtain ⟨z, hz, hzp⟩ := h
  exact ⟨z, hz, mem_cyl_trans hzp (mem_cyl_symm hp)⟩

variable (hZ : ∀ z ∈ Z, ∀ w ∈ Z, w ∈ cyl z a → w = z)
include hZ

theorem rep_congr {p p' : Pt} (hp : p' ∈ cyl p a) (h : HasZ Z a p) : rep Z a p' = rep Z a p := by
  have h' := hasZ_congr hp h
  refine hZ _ (rep_mem h) _ (rep_mem h') ?_
  exact mem_cyl_trans (rep_mem_cyl p') (mem_cyl_trans hp (mem_cyl_symm (rep_mem_cyl p)))

theorem rep_of_mem {p : Pt} (hp : p ∈ Z) : rep Z a p = p :=
  have h : HasZ Z a p := ⟨p, hp, mem_cyl_self p a⟩
  hZ _ hp _ (rep_mem h) (rep_mem_cyl p)

omit hZ in
theorem ne_of_not_mem_cyl {p q : Pt} (h : p ∉ cyl q a) : rep Z a p ≠ rep Z a q := fun h1 =>
  h (mem_cyl_trans (mem_cyl_symm (rep_mem_cyl p)) (h1 ▸ rep_mem_cyl q))

/-- The points `p`, `q` lie in different cylinders over `a`, and both cylinders contain a point of `Z`. -/
def Cross (Z : Set Pt) (a : Cols) (p q : Pt) : Prop := p ∉ cyl q a ∧ HasZ Z a p ∧ HasZ Z a q

omit hZ in
theorem Cross.symm {p q : Pt} (h : Cross Z a p q) : Cross Z a q p :=
  ⟨fun h1 => h.1 (mem_cyl_symm h1), h.2.2, h.2.1⟩

omit hZ in
theorem Cross.congr {p q p' q' : Pt} (h : Cross Z a p q) (hp : p' ∈ cyl p a) (hq : q' ∈ cyl q a) : Cross Z a p' q' :=
  ⟨fun h1 => h.1 (mem_cyl_trans (mem_cyl_symm hp) (mem_cyl_trans h1 hq)), hasZ_congr hp h.2.1, hasZ_congr hq h.2.2⟩

open Classical in
/-- The relation of the extension: between two different cylinders over `a` that contain points of `Z` use the given selection `η`
at these points, and otherwise compare lexicographically. -/
def Rel (Z : Set Pt) (a : Cols) (η : Set Pt → Pt) (p q : Pt) : Prop :=
  if Cross Z a p q then η {rep Z a p, rep Z a q} = rep Z a p else lex p q

omit hZ in
/-- The relation of the extension decides every pair of different points. -/
theorem rel_total {η : Set Pt → Pt} (hη : ∀ S ∈ finiteFamily Pt 2, S ⊆ Z → η S ∈ S) {p q : Pt} (hpq : p ≠ q) :
    Rel Z a η p q ↔ ¬ Rel Z a η q p := by
  by_cases hC : Cross Z a p q
  · have hC' := hC.symm
    simp only [Rel, hC, hC', ↓reduceIte]
    have hne : rep Z a p ≠ rep Z a q := ne_of_not_mem_cyl hC.1
    have h1 : η {rep Z a p, rep Z a q} ∈ ({rep Z a p, rep Z a q} : Set Pt) := by
      refine hη _ (pair_mem _ _) ?_
      rintro z (rfl | rfl)
      · exact rep_mem hC.2.1
      · exact rep_mem hC.2.2
    rw [Set.pair_comm (rep Z a q) (rep Z a p)]
    rcases h1 with h1 | h1
    · rw [h1]
      exact iff_of_true rfl hne
    · rw [mem_singleton_iff] at h1
      rw [h1]
      exact iff_of_false hne.symm (fun h => h rfl)
  · have hC' : ¬ Cross Z a q p := fun h => hC h.symm
    simp only [Rel, hC, hC', ↓reduceIte]
    exact lex_total hpq

/-- The relation of the extension is stable on small cylinders. -/
theorem rel_open {η : Set Pt → Pt} {p q : Pt} (h : Rel Z a η p q) :
    ∃ U V : Set Pt, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ ∀ p' ∈ U, ∀ q' ∈ V, Rel Z a η p' q' := by
  have h1 : ∃ c, lex p q → ∀ b, lt c b → ∀ p' ∈ cyl p b, ∀ q' ∈ cyl q b, lex p' q' := by
    by_cases hl : lex p q
    · obtain ⟨c, hc⟩ := lex_stable hl
      exact ⟨c, fun _ => hc⟩
    · exact ⟨a, fun h => absurd h hl⟩
  obtain ⟨c, hc⟩ := h1
  obtain ⟨b, hb⟩ := exists_bound (S := {a, c}) (by simp)
  have hab : lt a b := hb a (by simp)
  refine ⟨cyl p b, cyl q b, isOpen_cyl p b, isOpen_cyl q b, mem_cyl_self p b, mem_cyl_self q b, fun p' hp q' hq => ?_⟩
  have hp' : p' ∈ cyl p a := cyl_mono hab hp
  have hq' : q' ∈ cyl q a := cyl_mono hab hq
  by_cases hC : Cross Z a p q
  · have hC' := hC.congr hp' hq'
    simp only [Rel, hC, ↓reduceIte] at h
    simp only [Rel, hC', ↓reduceIte]
    rw [rep_congr hZ hp' hC.2.1, rep_congr hZ hq' hC.2.2]
    exact h
  · have hC' : ¬ Cross Z a p' q' := fun h => hC (h.congr (mem_cyl_symm hp') (mem_cyl_symm hq'))
    simp only [Rel, hC, ↓reduceIte] at h
    simp only [Rel, hC', ↓reduceIte]
    exact hc h b (hb c (by simp)) p' hp q' hq

/-- The relation of the extension contains the relation of the given selection on `Z`. -/
theorem rel_of_mem {η : Set Pt → Pt} {p q : Pt} (hp : p ∈ Z) (hq : q ∈ Z) (hpq : p ≠ q) (h : η {p, q} = p) :
    Rel Z a η p q := by
  have hC : Cross Z a p q := ⟨fun h1 => hpq (hZ q hq p hp h1), ⟨p, hp, mem_cyl_self p a⟩, ⟨q, hq, mem_cyl_self q a⟩⟩
  simp only [Rel, hC, ↓reduceIte]
  rw [rep_of_mem hZ hp, rep_of_mem hZ hq]
  exact h

end Extension

/-- Every weak selection for a countable subset of the space extends to a continuous weak selection for the space. -/
theorem weakSelectionsExtend {Z : Set Pt} (hZ : Z.Countable) : WeakSelectionsExtend Z := by
  intro η hη
  obtain ⟨a, ha⟩ := exists_level hZ
  have hη' : ∀ S ∈ finiteFamily Pt 2, S ⊆ Z → η S ∈ S := fun S hS hSZ => hη.2 S ⟨hS, hSZ⟩
  obtain ⟨f, hf, hfR⟩ := exists_selection_two (Rel Z a η) (fun p q hpq => rel_total hη' hpq)
    (fun p q _ h => rel_open ha h)
  exact ⟨f, hf, eq_of_rel hf.2 hfR hη' (fun p hp q hq hpq h => rel_of_mem ha hp hq hpq h)⟩

/-- No point of the space is isolated in the space. -/
theorem not_isolated (x : Pt) (U : Set Pt) (hU : IsOpen U) : U ∩ univ ≠ {x} := by
  intro h
  rw [inter_univ] at h
  exact not_isOpen_singleton x (h ▸ hU)

end CylinderSpace

/-- X is scattered: every nonempty subset has a point that is isolated in it. -/
def Scattered (X : Type*) [TopologicalSpace X] : Prop := ∀ A : Set X, A.Nonempty → ∃ x ∈ A, ∃ U, IsOpen U ∧ U ∩ A = {x}

/-- Question 8 has a negative answer: there is a Hausdorff space that is not scattered, in which every weak selection for a
countable discrete subspace extends to a continuous weak selection. -/
theorem question_8 : ¬ ∀ (X : Type) [TopologicalSpace X] [T2Space X],
    (∀ Z : Set X, Z.Countable → DiscreteTopology Z → WeakSelectionsExtend Z) → Scattered X := by
  intro h
  obtain ⟨x, -, U, hU, hUx⟩ := h CylinderSpace.Pt (fun Z hZ _ => CylinderSpace.weakSelectionsExtend hZ) univ
    ⟨Classical.arbitrary _, trivial⟩
  exact CylinderSpace.not_isolated x U hU hUx

#print axioms question_8
