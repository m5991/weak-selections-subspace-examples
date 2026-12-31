# Extension of weak selections from discrete and from countable subspaces: two examples

**Questions** (V. Gutev [Gu]). Question 8: "Let X be a space such that for every countable discrete
subspace Z ⊂ X, each weak selection for Z can be extended to a continuous weak selection for X. Then, is
it true that X is a scattered space?" Question 9: "Let X be a countably tight space such that for every
countable discrete subspace Z ⊂ X, each weak selection for Z can be extended to a continuous weak
selection for X. Then, is it true that X is discrete?" Question 10: "Let X be a space such that for every
discrete subspace Z ⊂ X, each weak selection for Z can be extended to a continuous weak selection for X.
Then what can one say about X? Does there exist a non-discrete space X with this property?" Question 19:
"Let X be a space such that for every subspace Z ⊂ X, each continuous weak selection for Z can be extended
to a continuous weak selection for X. Then what can one say about X? Does there exist a non-discrete space
X with this property?"

A *weak selection* for Z is a map f on the subsets of Z with one or two points such that f(S) ∈ S; it is
continuous if it is continuous for the Vietoris topology. A space is *scattered* if every nonempty subset
has a point that is isolated in it, and *countably tight* if every point of the closure of a set A is in
the closure of a countable subset of A. All spaces in [Gu] are infinite Hausdorff spaces. The subspaces Z
in these questions need not be closed.

**Theorem 1** [`exists_space_all_subspaces`, `question_9`, `question_10_19`]. Let X = ω ∪ {p}, where the
points of ω are isolated and the neighbourhoods of p are the sets {p} ∪ A for the sets A of a free
ultrafilter on ω. Then X is a countable (so countably tight) infinite Hausdorff space that is not
discrete, and for every subspace Z ⊂ X every continuous weak selection for Z can be extended to a
continuous weak selection for X. So the answer to Question 9 is no, and the answer to the second part of
Question 10 and of Question 19 is yes.

**Theorem 2** [`question_8`]. Let I be an uncountable well-ordered set in which every element has
countably many predecessors (for example ω₁), and let X be the set of all functions from I to {0,1} with
the topology that has as a base the sets C(f, a) = {g : g(i) = f(i) for all i < a}, f ∈ X, a ∈ I. Then X
is an infinite Hausdorff space without isolated points, so not scattered, and for every countable set Z ⊂
X every weak selection for Z can be extended to a continuous weak selection for X. So the answer to
Question 8 is no.

The first parts of Questions 10 and 19 ("what can one say about X?") are not answered here. The space of
Theorem 2 does not have the property of Question 10. Both theorems are in the Lean file. Earlier work that
is close to Theorem 1 is described in section 4.

## 1. Tournaments

For a weak selection f for Z and two different points x, y ∈ Z we say that x *beats* y if f({x,y}) = x. Of
two different points exactly one beats the other. We use the criterion of V. Gutev and T. Nogura [GN,
Theorem 3.1], see [Gu, section 2]:

(1.1) *Let X be a Hausdorff space and Z ⊂ X. A weak selection for Z is continuous if and only if for all x
≠ y in Z such that x beats y there are neighbourhoods U of x and V of y in Z such that u beats v for all u
∈ U, v ∈ V with u ≠ v.* [`exists_selection_two`, `eta_const`]

So we have to extend a tournament on Z with this property to one on X with this property. If Z is
discrete, every weak selection for Z is continuous.

## 2. Proof of Theorem 1

Let 𝓕 be the free ultrafilter. X is Hausdorff: p and n ∈ ω are separated by {p} ∪ (ω \ {n}) and {n},
because ω \ {n} ∈ 𝓕. The set {p} is not open, because ∅ ∉ 𝓕. X is countable, so countably tight.

Let Z ⊂ X, let η be a continuous weak selection for Z, and A = Z ∩ ω. We define a tournament T on ω:
* for m, n ∈ A: as η;
* for m ∈ A and n ∉ A: n beats m if p ∈ Z and p beats m for η; otherwise m beats n. (So a point outside A
  does against the points of A what p does, if p ∈ Z.)
* for m, n ∉ A: the smaller number beats the larger one.

Now let Φ be T on ω, and for d ∈ ω let p beat d if the set B_d = {n ∈ ω : n ≠ d, n beats d for T} is in 𝓕,
and let d beat p otherwise. In the second case the set B′_d = {n ∈ ω : n ≠ d, d beats n for T} is in 𝓕,
because B_d ∪ B′_d = ω \ {d} ∈ 𝓕 and 𝓕 is an ultrafilter.

*Φ has the property of (1.1).* Two points of ω are isolated. If p beats d, take U = {p} ∪ B_d and V = {d};
if d beats p, take U = {d} and V = {p} ∪ B′_d. (In the Lean file the set that is tested may also contain d
itself; this does not change whether it is in 𝓕.)

*Φ extends η.* On the pairs of points of A this holds by the definition of T. Let p ∈ Z and d ∈ A. We
show: B_d ∈ 𝓕 if and only if p beats d for η. Case A ∈ 𝓕. By (1.1) for η there is S ∈ 𝓕 such that all n ∈
S ∩ A, n ≠ d, do against d what p does for η. The set (S ∩ A) \ {d} is in 𝓕, and it is contained in B_d if
p beats d, and in B′_d if d beats p. Case A ∉ 𝓕. Then ω \ A ∈ 𝓕, and by the definition of T a point n ∉ A
beats d if and only if p beats d for η. So ω \ A is contained in B_d if p beats d, and in B′_d if d beats
p. In both cases, if d beats p then B′_d ∈ 𝓕, so B_d ∉ 𝓕. ∎

The three statements in the Lean file follow: for Question 9 the hypothesis holds for all subspaces, in
particular for the countable discrete ones.

## 3. Proof of Theorem 2

For a ≤ b we have C(g, b) ⊂ C(f, a) if g ∈ C(f, a); so the sets C(f, a) are a base, and the sets C(f, a)
with a fixed a are a partition of X into open sets. If f ≠ g, let i be the first place with f(i) ≠ g(i)
and a > i (I has no largest element, because I is uncountable and the initial segments are countable);
then C(f, a) and C(g, a) are disjoint. So X is Hausdorff. Every C(f, a) contains a point other than f
(change f at a), so no point is isolated, and X, as a subset of itself, has no isolated point: X is not
scattered.

*The lexicographic tournament.* For f ≠ g let f beat g if f(i) = 0 and g(i) = 1 at the first place i where
they differ [`lex`]. This has the property of (1.1): take U = C(f, a), V = C(g, a) with a > i.

*Extension.* Let Z ⊂ X be countable and η a weak selection for Z. For two different points of Z choose a
place where they differ. The set of these places is countable, and so is the set of all elements of I that
are below or equal to one of them; so there is a ∈ I above all of them [`exists_bound`, `exists_level`].
Then every set C(f, a) contains at most one point of Z. Define Φ: if f and g are in two different sets
C(f, a) ≠ C(g, a) that both contain a point of Z, say z and w, let f beat g if z beats w for η; in all
other cases let f beat g if f beats g in the lexicographic tournament [`Rel`]. Φ is a tournament, and it
extends η. It has the property of (1.1): in the first case take U = C(f, a) and V = C(g, a). In the second
case let U = C(f, b) and V = C(g, b) be as for the lexicographic tournament with b ≥ a; for f′ ∈ U and g′
∈ V we have C(f′, a) = C(f, a) and C(g′, a) = C(g, a), so the pair (f′, g′) is in the second case too. ∎

## 4. Remarks and earlier work (not in the Lean file)

* *Theorem 1 and filter spaces.* The space X is a "filter space" X_p. For a free filter p on an infinite
  cardinal, [GMNT, Lemma 3.3] (quoted there from an earlier paper) says that X_p is weakly orderable with
  p as the last, or the first, point if and only if some nested family of neighbourhoods of p has the
  intersection {p}. For a free ultrafilter p, [GMNT, Corollary 3.4] states that X_p is a CWS-space with
  cws(X_p) = χ(X_p); its proof verifies the condition of the lemma, which gives weak orderability and so a
  continuous weak selection (see also [MSY, Corollary 3.11]). Further, [MSY, Proposition 3.12] proves that
  for an ultrafilter p every linear order of the isolated points extends to a linear order of X_p whose
  order topology is coarser than the topology of X_p. For Z = ω and linear orders the cut by the
  ultrafilter is the same as in section 2 (there one also has to keep the order transitive, and the set of
  isolated points is arbitrary). We found no statement about arbitrary continuous weak selections or about
  subspaces Z that contain p: [GMNT] has no result on the extension of weak selections from subspaces, and
  the extension results of [GGN] that the survey describes [Gu, Theorem 6.5 and the text after Corollary
  6.6] go from the sets with at most two points to the sets with at most three points of the same space
  (for example for a space with only one point that is not isolated), not from a subspace to the space. We
  read [GGN] only through the survey.
* *Why an ultrafilter.* In a space as in Questions 8 to 10 there is no nontrivial convergent sequence [Gu,
  Proposition 3.8]; compare also [Gu, Proposition 4.5]. For a space ω ∪ {p} with a free filter that is not
  an ultrafilter, the property of Question 9 fails: ω is the union of two disjoint sets that both have p
  in their closure; take q in one of them, let q beat the other points of this set and lose to the points
  of the second set; this weak selection for ω has no continuous extension, by (1.1) at the pair p, q.
* *Theorem 2 and P-spaces.* In the space of Theorem 2 every countable set is closed and discrete, and
  countable intersections of open sets are open. Theorem 2 also follows from [Gu, Proposition 3.3]: in a
  regular space in which all countable intersections of open sets are open, the points of a countable set
  have a discrete family of clopen neighbourhoods; so every such space without isolated points that has a
  continuous weak selection is an example.
* The space of Theorem 2 does not have the property of Question 10: the functions e_α with the value 1 at
  α only form a discrete set, and every neighbourhood of the function 0 contains all e_α from some α on;
  let e_0 beat the e_α with α a limit and lose to the others; no neighbourhood of 0 has one result against
  e_0. (The argument of [Gu, Proposition 3.8].)
* Theorem 1 needs a free ultrafilter on ω, which exists in ZFC by the axiom of choice.

## 5. The Lean file

`SubspaceSelections.lean` contains complete proofs of both theorems, for these concrete spaces: for
Theorem 1 with one fixed free ultrafilter, not for all. The space of Theorem 1 is the type `Option ℕ`
(`none` is p) with the ultrafilter `hyperfilter ℕ` of Mathlib; `UltrafilterSpace.weakSelectionsExtend` is
the extension for every subspace. The space of Theorem 2 is `CylinderSpace.Pt`, over an uncountable set of
0-1 sequences with a well-order with countable initial segments (`Cols`, `lt`);
`CylinderSpace.weakSelectionsExtend` is the extension for every countable subset. `WeakSelectionsExtend Z`
says that every continuous weak selection for Z extends to a continuous weak selection for X; the
definitions of a continuous weak selection (`IsSelection`, `finiteFamily`) are copied from the
formal-conjectures project. `CountablyTight` and `Scattered` are defined in the file. In `question_8` and
`question_9` the space is infinite; this is not part of these two statements (it is part of
`exists_space_all_subspaces`; for the second space it is the instance `Infinite CylinderSpace.Pt`).

## References

* [GGN] S. García-Ferreira, V. Gutev, T. Nogura, *Extensions of 2-point selections*, New Zealand J. Math.
  38 (2008), 1–8. (Known to us only through [Gu].)
* [GMNT] S. García-Ferreira, K. Miyazaki, T. Nogura, A. H. Tomita, *Topologies generated by weak selection
  topologies*, Houston J. Math. 39 (2013), 1385–1399.
* [GN] V. Gutev, T. Nogura, *Selections and order-like relations*, Appl. Gen. Topol. 2 (2001), 205–218.
* [Gu] V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2.
* [MSY] K. Motooka, D. Shakhmatov, T. Yamauchi, *The existence of continuous weak selections and
  orderability-type properties in products and filter spaces*, Topology Appl. 232 (2017),
  arXiv:1608.07144.
