module

public import NonGaussianQFT.Grid.Basic
public import NonGaussianQFT.Energy.Covariance

/-! Reflection through the middle of the bonds joining layers `-1` and `0`.
The two half-configurations are independent summation variables. The coupling
across the cut is a positive kernel by the two characters of a Boolean spin. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Bond

open Grid FiniteSpin RandomCurrent

/-- Reflection in the coordinate plane at height `-1/2`. -/
def site (i : Fin 3) (x : Site) : Site := reflectSite i x + Pi.single i (-1)

@[simp] theorem height (i : Fin 3) (x : Site) : site i x i = -x i - 1 := by
  simp [site, reflectSite_apply, sub_eq_add_neg]

private theorem transverse {i j : Fin 3} (h : j ≠ i) (x : Site) : site i x j = x j := by
  simp [site, reflectSite_apply, h]

@[simp] theorem invol (i : Fin 3) (x : Site) : site i (site i x) = x := by
  ext j
  by_cases h : j = i
  · subst j
    rw [height, height]
    omega
  · rw [transverse h, transverse h]

/-- A finite domain invariant under the reflection. -/
structure Domain (i : Fin 3) where
  sites : Finset Site
  stable : ∀ x, site i x ∈ sites ↔ x ∈ sites

variable {i : Fin 3}

private def flip (i : Fin 3) (e : BoxBond) : BoxBond :=
  (if e.2 = i then site i (boxBondTarget e) else site i e.1, e.2)

private theorem flip_target (i : Fin 3) (e : BoxBond) :
    boxBondTarget (flip i e) = if e.2 = i then site i e.1 else site i (boxBondTarget e) := by
  rcases e with ⟨x, k⟩
  ext j
  by_cases hk : k = i
  · subst k
    by_cases hj : j = i
    · subst j
      simp [boxBondTarget, flip]
      omega
    · simp [boxBondTarget, flip, transverse hj, hj]
  · by_cases hj : j = i
    · subst j
      simp [boxBondTarget, flip, hk, Ne.symm hk]
    · simp [boxBondTarget, flip, hk, transverse hj]

private theorem flip_invol (i : Fin 3) (e : BoxBond) : flip i (flip i e) = e := by
  have hs : (flip i e).2 = e.2 := rfl
  exact Prod.ext (by
    change (if (flip i e).2 = i then site i (boxBondTarget (flip i e))
      else site i (flip i e).1) = e.1
    rw [flip_target]
    by_cases he : e.2 = i <;> simp [flip, he]) hs

private theorem height_le (i : Fin 3) (e : BoxBond) : e.1 i ≤ boxBondTarget e i := by
  simp only [boxBondTarget, Pi.add_apply, Pi.single_apply]
  split <;> omega

private theorem flip_mem (D : Domain i) (e : BoxBond) (he : e ∈ bonds D.sites) :
    flip i e ∈ bonds D.sites := by
  obtain ⟨ha, hb⟩ := mem_bonds.mp he
  rw [mem_bonds, flip_target]
  by_cases h : e.2 = i <;> simp [flip, h, D.stable, ha, hb]

/-- Only the bonds normal to the cut meet both halves. -/
private theorem crossing (e : BoxBond) (ha : ¬ 0 ≤ e.1 i) (hb : 0 ≤ boxBondTarget e i) :
    site i (boxBondTarget e) = e.1 := by
  have hi : e.2 = i := by
    by_contra hn
    simp [boxBondTarget, Ne.symm hn] at hb
    contradiction
  ext j
  by_cases hj : j = i
  · subst j
    rw [height]
    simp only [boxBondTarget, Pi.add_apply, hi, Pi.single_eq_same] at hb ⊢
    omega
  · rw [transverse hj]
    simp [boxBondTarget, hi, hj]

/-- Spins outside the domain contribute zero to the linear observables. -/
private def spin (D : Finset Site) (σ : ↥D → Bool) (x : Site) : ℝ :=
  if h : x ∈ D then sign (σ ⟨x, h⟩) else 0

private def interaction (s : Site → ℝ) (e : BoxBond) : ℝ :=
  criticalBeta * (s e.1 * s (boxBondTarget e))

private def weight (D : Finset Site) (σ : ↥D → Bool) : ℝ :=
  Real.exp (∑ e ∈ bonds D, interaction (spin D σ) e)

namespace Domain

variable (D : Domain i)

private def half : Finset Site := D.sites.filter fun x => 0 ≤ x i

@[simp] private theorem mem_half {x : Site} : x ∈ D.half ↔ x ∈ D.sites ∧ 0 ≤ x i :=
  Finset.mem_filter

private abbrev HalfConfig := ↥D.half → Bool

private def glue (p n : D.HalfConfig) (x : ↥D.sites) : Bool :=
  if hx : 0 ≤ x.val i then p ⟨x.val, D.mem_half.mpr ⟨x.property, hx⟩⟩
  else n ⟨site i x.val, D.mem_half.mpr ⟨(D.stable _).mpr x.property, by rw [height]; omega⟩⟩

private theorem glue_pos (p n : D.HalfConfig) (x : ↥D.half) :
    D.glue p n ⟨x.val, (D.mem_half.mp x.property).1⟩ = p x := by
  simp [glue, (D.mem_half.mp x.property).2]

private theorem glue_neg (p n : D.HalfConfig) (x : ↥D.half) :
    D.glue p n ⟨site i x.val, (D.stable _).mpr (D.mem_half.mp x.property).1⟩ = n x := by
  have hx := (D.mem_half.mp x.property).2
  have hn : ¬ 0 ≤ site i x.val i := by rw [height]; omega
  simp only [glue, dite_eq_right hn]
  exact congrArg n (Subtype.ext (invol _ _))

private def glueEquiv : D.HalfConfig × D.HalfConfig ≃ (↥D.sites → Bool) where
  toFun pn := D.glue pn.1 pn.2
  invFun σ := (fun x => σ ⟨x.val, (D.mem_half.mp x.property).1⟩,
    fun x => σ ⟨site i x.val, (D.stable _).mpr (D.mem_half.mp x.property).1⟩)
  left_inv pn := Prod.ext (funext (D.glue_pos pn.1 pn.2)) (funext (D.glue_neg pn.1 pn.2))
  right_inv σ := by
    ext x
    dsimp only [glue]
    split
    · rfl
    · exact congrArg σ (Subtype.ext (invol _ _))

private theorem spin_pos (p n : D.HalfConfig) (x : Site) (hx : 0 ≤ x i) :
    spin D.sites (D.glue p n) x = spin D.half p x := by
  by_cases h : x ∈ D.sites
  · have ha := D.mem_half.mpr ⟨h, hx⟩
    simp only [spin, dite_eq_left h, dite_eq_left ha]
    exact congrArg sign (D.glue_pos p n ⟨x, ha⟩)
  · simp [spin, h]

private theorem spin_neg (p n : D.HalfConfig) (x : Site) (hx : 0 ≤ x i) :
    spin D.sites (D.glue p n) (site i x) = spin D.half n x := by
  by_cases h : x ∈ D.sites
  · have ha := D.mem_half.mpr ⟨h, hx⟩
    simp only [spin, dite_eq_left ((D.stable _).mpr h), dite_eq_left ha]
    exact congrArg sign (D.glue_neg p n ⟨x, ha⟩)
  · simp [spin, h, D.stable]

private def positive : Finset BoxBond := (bonds D.sites).filter fun e => 0 ≤ e.1 i

private def negative : Finset BoxBond :=
  ((bonds D.sites).filter fun e => ¬ 0 ≤ e.1 i).filter fun e => ¬ 0 ≤ boxBondTarget e i

private def cut : Finset BoxBond :=
  ((bonds D.sites).filter fun e => ¬ 0 ≤ e.1 i).filter fun e => 0 ≤ boxBondTarget e i

private theorem flip_negative {e : BoxBond} (he : e ∈ D.positive) : flip i e ∈ D.negative := by
  obtain ⟨hm, ha⟩ := Finset.mem_filter.mp he
  have hb := ha.trans (height_le i e)
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨flip_mem D e hm, ?_⟩, ?_⟩
  · by_cases h : e.2 = i <;> simp only [flip, h, ↓reduceIte, height] <;> omega
  · rw [flip_target]
    split <;> rw [height] <;> omega

private theorem flip_positive {e : BoxBond} (he : e ∈ D.negative) : flip i e ∈ D.positive := by
  obtain ⟨he', hb⟩ := Finset.mem_filter.mp he
  obtain ⟨hm, ha⟩ := Finset.mem_filter.mp he'
  refine Finset.mem_filter.mpr ⟨flip_mem D e hm, ?_⟩
  by_cases h : e.2 = i <;> simp only [flip, h, ↓reduceIte, height] <;> omega

private def halfWeight (p : D.HalfConfig) : ℝ :=
  Real.exp (∑ e ∈ D.positive, interaction (spin D.half p) e)

private def face (e : BoxBond) (p : D.HalfConfig) : ℝ := spin D.half p (boxBondTarget e)

private theorem face_abs (e : BoxBond) (he : e ∈ D.cut) (p : D.HalfConfig) :
    |D.face e p| = 1 := by
  obtain ⟨he', hb⟩ := Finset.mem_filter.mp he
  have ht := (mem_bonds.mp (Finset.mem_filter.mp he').1).2
  simp only [face, spin, dite_eq_left (D.mem_half.mpr ⟨ht, hb⟩), sign]
  split <;> norm_num

/-- Internal bonds of the negative half, reindexed by the reflection. -/
private theorem negative_sum (p n : D.HalfConfig) :
    ∑ e ∈ D.negative, interaction (spin D.sites (D.glue p n)) e =
      ∑ e ∈ D.positive, interaction (spin D.half n) e := by
  symm
  refine Finset.sum_nbij' (flip i) (flip i) (fun _ => D.flip_negative)
    (fun _ => D.flip_positive) (fun e _ => flip_invol i e) (fun e _ => flip_invol i e) ?_
  intro e he
  have ha := (Finset.mem_filter.mp he).2
  have hb := ha.trans (height_le i e)
  rw [interaction, interaction, flip_target]
  by_cases h : e.2 = i <;>
    simp only [flip, h, ↓reduceIte, D.spin_neg p n _ ha, D.spin_neg p n _ hb]
  rw [mul_comm (spin D.half n e.1)]

/-- The only joint factor left after splitting the weight is the product of
the crossing bond weights. -/
private theorem weight_glue (p n : D.HalfConfig) :
    weight D.sites (D.glue p n) = D.halfWeight p * D.halfWeight n *
      Real.exp (∑ e ∈ D.cut, criticalBeta * (D.face e p * D.face e n)) := by
  let f := interaction (spin D.sites (D.glue p n))
  have hp : ∑ e ∈ D.positive, f e = ∑ e ∈ D.positive, interaction (spin D.half p) e := by
    refine Finset.sum_congr rfl fun e he => ?_
    have ha := (Finset.mem_filter.mp he).2
    have hb := ha.trans (height_le i e)
    simp only [f, interaction, D.spin_pos p n _ ha, D.spin_pos p n _ hb]
  have hc : ∑ e ∈ D.cut, f e = ∑ e ∈ D.cut, criticalBeta * (D.face e p * D.face e n) := by
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨he', hb⟩ := Finset.mem_filter.mp he
    have ha := (Finset.mem_filter.mp he').2
    have hn := D.spin_neg p n _ hb
    rw [crossing e ha hb] at hn
    simp only [f, interaction, face, hn, D.spin_pos p n _ hb]
    rw [mul_comm (spin D.half n _)]
  have hs : ∑ e ∈ bonds D.sites, f e =
      (∑ e ∈ D.positive, f e) + ((∑ e ∈ D.cut, f e) + ∑ e ∈ D.negative, f e) := by
    unfold positive cut negative
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not]
  change Real.exp (∑ e ∈ bonds D.sites, f e) = _
  rw [hs, hp, hc, show ∑ e ∈ D.negative, f e = _ from D.negative_sum p n,
    Real.exp_add, Real.exp_add, halfWeight, halfWeight]
  ac_rfl

end Domain

/-- Expand one crossing interaction into its constant and spin characters.
The second character is absorbed into each of the two test functions. -/
private theorem kernel_nonneg {A E : Type} [Fintype A] (S : Finset E) (b : E → A → ℝ)
    (hb : ∀ e ∈ S, ∀ p, |b e p| = 1) (f : A → ℝ) :
    0 ≤ ∑ p, ∑ n, f p * f n * Real.exp (∑ e ∈ S, criticalBeta * (b e p * b e n)) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_comm]
    simpa [sq, Finset.sum_mul, Finset.mul_sum] using sq_nonneg (∑ p, f p)
  | insert e S he ih =>
    have hS (a : E) (ha : a ∈ S) := hb a (Finset.mem_insert_of_mem ha)
    have hex (p n : A) :
        Real.exp (criticalBeta * (b e p * b e n)) =
          Real.cosh criticalBeta + Real.sinh criticalBeta * (b e p * b e n) := by
      have habs : |b e p * b e n| = 1 := by
        rw [abs_mul, hb e (by simp), hb e (by simp), one_mul]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with h | h
      · rw [h, mul_one, mul_one, Real.cosh_add_sinh]
      · rw [h, mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]
    refine (add_nonneg (mul_nonneg (Real.cosh_pos criticalBeta).le (ih hS f))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr criticalBeta_nonneg)
        (ih hS (fun p => f p * b e p)))).trans_eq ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_insert he, Real.exp_add, hex]
    ring

private theorem weight_eq (D : Finset Site) (σ : ↥D → Bool) :
    boltzmann ((graph D).edges Finset.univ) (edgeExponents (graph D).left (graph D).right)
      (graph D).coupling σ = weight D σ := by
  have h : (graph D).edges Finset.univ = Finset.univ := by ext; simp
  simp only [boltzmann, h, weight, edgeExponents, monomial_add, monomial_single, coupling_eq]
  congr 1
  rw [← Finset.sum_coe_sort (bonds D) (interaction (spin D σ))]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨hx, hy⟩ := mem_bonds.mp e.property
  simp only [interaction, spin, dite_eq_left hx, dite_eq_left hy]
  rfl

private theorem G_eq (D : Finset Site) (x y : Site) :
    G D x y = (∑ σ, weight D σ * (spin D σ x * spin D σ y)) / ∑ σ, weight D σ := by
  by_cases hx : x ∈ D
  · by_cases hy : y ∈ D
    · rw [G_of_mem hx hy, Graph.corr_eq_expectation]
      simp only [expectation, numerator, weight_eq, monomial_add, monomial_single, monomial_zero,
        spin, dite_eq_left hx, dite_eq_left hy, mul_one]
    · simp [G, spin, hy]
  · simp [G, spin, hx]

/-- Reflection positivity for the covariance of the finite free domain. -/
theorem Domain.pairing_nonneg (D : Domain i) (u : Profile)
    (hu : ∀ x ∈ u.support, 0 ≤ x i) :
    0 ≤ ∑ x ∈ u.support, ∑ y ∈ u.support, u x * u y * G D.sites x (site i y) := by
  let A (p : D.HalfConfig) := ∑ x ∈ u.support, u x * spin D.half p x
  simp only [G_eq, ← mul_div_assoc, ← Finset.sum_div]
  refine div_nonneg ?_ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  simp only [Finset.mul_sum, Finset.sum_comm (s := u.support)
    (t := (Finset.univ : Finset (↥D.sites → Bool)))]
  rw [← D.glueEquiv.sum_comp, Fintype.sum_prod_type]
  refine (kernel_nonneg D.cut D.face D.face_abs (fun p => A p * D.halfWeight p)).trans_eq ?_
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [Domain.glueEquiv, Equiv.coe_fn_mk, D.weight_glue, A, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [D.spin_pos p n x (hu x hx), D.spin_neg p n y (hu y hy)]
  ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Bond
end
