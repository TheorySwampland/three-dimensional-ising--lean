module

public import Mathlib.MeasureTheory.Integral.Pi
public import StressTensor.IsingIII.RealTime.Word.Ordered
public import StressTensor.IsingIII.RealTime.Pinch.Single

/-! Spacetime integrals for the original field with positive heat on
both sides. The integrand at a configuration is an ordered product of
time translates of the spatially indexed operators. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

open MeasureTheory
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place foot)

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem integral_cons {g : Config 2 (n+1) → E} (hg : Integrable g) :
    (∫ q, g q) = ∫ p, ∫ q : Config 2 n, g (Fin.cons p q) := by
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0).symm
  have hi := hm.integrable_comp_of_integrable hg
  refine (hm.integral_comp' g).symm.trans ((integral_prod _ hi).trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  exact congrArg g (Fin.insertNth_zero' p q)

def weight (f : Fin n → 𝓢(Point 2, ℂ)) (q : Config 2 n) : ℂ := ∏ i, f i (q i)

theorem weight_cons (f : Fin (n+1) → 𝓢(Point 2, ℂ)) (p : Point 2) (q : Config 2 n) :
    weight f (Fin.cons p q) = f 0 p * weight (Fin.tail f) q := by
  unfold weight
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]

theorem continuous_weight (f : Fin n → 𝓢(Point 2, ℂ)) : Continuous (weight f) := by
  unfold weight
  exact continuous_finsetProd Finset.univ fun i _ => (f i).continuous.comp (continuous_apply i)

theorem integrable_weight (f : Fin n → 𝓢(Point 2, ℂ)) : Integrable (weight f) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := fun i => (f i : Point 2 → ℂ))
    (fun i => (f i).integrable)

def factors (B : Fin n → Point 2 → E →L[ℂ] E) (q : Config 2 n) : E →L[ℂ] E :=
  (List.ofFn fun i => B i (q i)).prod

theorem factors_succ (B : Fin (n+1) → Point 2 → E →L[ℂ] E) (q : Config 2 (n+1)) (x : E) :
    factors B q x = B 0 (q 0) (factors (Fin.tail B) (Fin.tail q) x) := by
  rw [factors, List.ofFn_succ, List.prod_cons]
  rfl

variable (B : Fin n → Point 2 → E →L[ℂ] E) {K : Fin n → ℝ}

theorem continuous_factors (hc : ∀ i, Continuous (fun p : Point 2 × E => B i p.1 p.2))
    (x : E) : Continuous (fun q => factors B q x) := by
  induction n with
  | zero => exact continuous_const (y := x)
  | succ n ih =>
    have ht : Continuous (Fin.tail : Config 2 (n+1) → Config 2 n) :=
      continuous_pi fun i => continuous_apply i.succ
    have hy := (ih (Fin.tail B) (fun i => hc i.succ)).comp ht
    exact (hc 0).comp ((continuous_apply 0).prodMk hy) |>.congr
      (fun q => (factors_succ B q x).symm)

theorem factors_bound (hK : ∀ i, 0 ≤ K i)
    (hb : ∀ i p x, ‖B i p x‖ ≤ K i * ‖x‖) (q : Config 2 n) (x : E) :
    ‖factors B q x‖ ≤ (∏ i, K i) * ‖x‖ := by
  induction n with
  | zero => simp [factors, one_apply_eq_self]
  | succ n ih =>
    rw [factors_succ, Fin.prod_univ_succ, mul_assoc]
    exact (hb _ _ _).trans (mul_le_mul_of_nonneg_left
      (ih (Fin.tail B) (K := Fin.tail K) (fun i => hK i.succ)
        (fun i => hb i.succ) (Fin.tail q)) (hK 0))

theorem integrable_factors (f : Fin n → 𝓢(Point 2, ℂ))
    (hc : ∀ i, Continuous (fun p : Point 2 × E => B i p.1 p.2)) (hK : ∀ i, 0 ≤ K i)
    (hb : ∀ i p x, ‖B i p x‖ ≤ K i * ‖x‖) (x : E) :
    Integrable (fun q => weight f q • factors B q x) := by
  refine ((integrable_weight f).norm.mul_const ((∏ i, K i) * ‖x‖)).mono'
    ((continuous_weight f).smul (continuous_factors B hc x)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun q => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (factors_bound B hK hb q x) (norm_nonneg _)

variable [CompleteSpace E]

/-- Fubini with the order of the noncommuting operators unchanged. -/
theorem integral_factors (f : Fin n → 𝓢(Point 2, ℂ))
    (hc : ∀ i, Continuous (fun p : Point 2 × E => B i p.1 p.2)) (hK : ∀ i, 0 ≤ K i)
    (hb : ∀ i p x, ‖B i p x‖ ≤ K i * ‖x‖) (A : Fin n → E →L[ℂ] E)
    (he : ∀ i x, A i x = ∫ p, f i p • B i p x) (x : E) :
    (List.ofFn A).prod x = ∫ q, weight f q • factors B q x := by
  induction n with
  | zero =>
    have hm : volume (Set.univ : Set (Config 2 0)) = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure (Point 2)))
    simp [weight, factors, measureReal_def, one_apply_eq_self, hm]
  | succ n ih =>
    have hi := integrable_factors (Fin.tail B) (Fin.tail f) (K := Fin.tail K)
      (fun i => hc i.succ) (fun i => hK i.succ) (fun i => hb i.succ) x
    have ht := ih (Fin.tail B) (K := Fin.tail K) (Fin.tail f)
      (fun i => hc i.succ) (fun i => hK i.succ) (fun i => hb i.succ)
      (Fin.tail A) (fun i => he i.succ)
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, he,
      integral_cons (integrable_factors B f hc hK hb x)]
    change (∫ p, f 0 p • B 0 p ((List.ofFn (Fin.tail A)).prod x)) = _
    rw [ht]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← (B 0 p).integral_comp_comm hi, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [weight_cons, factors_succ, Fin.cons_zero, Fin.tail_cons, map_smul, mul_smul]

end Integral

/-- The operator whose action is the joint orbit of a compression. -/
def orbitOp (A : Place → GNS.space R →L[ℂ] GNS.space R) (p : Point 2) :
    GNS.space R →L[ℂ] GNS.space R :=
  (evolution R).U (p 0) * A (foot p) * (evolution R).U (-(p 0))

theorem orbitOp_apply (A : Place → GNS.space R →L[ℂ] GNS.space R) (p : Point 2)
    (x : GNS.space R) : orbitOp A p x = Pinch.orbit A (p, x) := rfl

theorem sandwich_spacetime (P : PointMatrix R) (f : 𝓢(Point 2, ℂ))
    {s t K : ℝ} {A : Place → GNS.space R →L[ℂ] GNS.space R}
    (hs : 0 < s) (ht : 0 < t) (he : P.Compression s t A)
    (ha : ∀ x, Continuous (fun y => A y x)) (hb : ∀ y, ‖A y‖ ≤ K)
    (x : GNS.space R) :
    Pinch.sandwich P f hs ht x = ∫ p, f p • orbitOp A p x := by
  simp_rw [orbitOp_apply]
  have hi : Integrable (fun p => f p • Pinch.orbit A (p, x)) := by
    have hc : Continuous (fun p => Pinch.orbit A (p, x)) :=
      (Pinch.orbit_continuous ha hb).comp (continuous_id.prodMk (continuous_const (y := x)))
    refine ((f.integrable (μ := volume)).norm.mul_const (K * ‖x‖)).mono'
      (f.continuous.smul hc).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (Pinch.orbit_bound hb p x) (norm_nonneg _)
  refine ext_inner_left ℂ fun y => ?_
  have hy : Smooth R ((timeHeat R).T s y) := smooth_heat (spectrum R) hs y
  have hx : Smooth R ((timeHeat R).T t x) := smooth_heat (spectrum R) ht x
  rw [Pinch.sandwich, ContinuousLinearMap.comp_apply, Transverse.E_inner hs.le,
    PointMatrix.heated_apply, P.field_spacetime _ hy hx, ← integral_inner hi]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [P.wave_heat hs ht A he, inner_smul_right, Pinch.orbit, Band.time_inner]

variable (P : Fin n → PointMatrix R) (f : Fin n → 𝓢(Point 2, ℂ))
    {s t K : Fin n → ℝ} {A : Fin n → Place → GNS.space R →L[ℂ] GNS.space R}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (he : ∀ i, (P i).Compression (s i) (t i) (A i))
    (ha : ∀ i x, Continuous (fun y => A i y x)) (hb : ∀ i y, ‖A i y‖ ≤ K i)

include ha hb in
theorem integrable_orbit (x : GNS.space R) :
    Integrable (fun q => weight f q • factors (fun i => orbitOp (A i)) q x) :=
  integrable_factors (fun i => orbitOp (A i)) f (K := K) (fun i => Pinch.orbit_continuous (ha i) (hb i))
    (fun i => (norm_nonneg _).trans (hb i 0)) (fun i => Pinch.orbit_bound (hb i)) x

include he ha hb

theorem ordered_integral_vector (x : GNS.space R) :
    Pinch.ordered P f hs ht x =
      ∫ q, weight f q • factors (fun i => orbitOp (A i)) q x :=
  integral_factors (fun i => orbitOp (A i)) f (K := K)
    (fun i => Pinch.orbit_continuous (ha i) (hb i))
    (fun i => (norm_nonneg _).trans (hb i 0)) (fun i => Pinch.orbit_bound (hb i))
    (fun i => Pinch.sandwich (P i) (f i) (hs i) (ht i))
    (fun i => sandwich_spacetime (P i) (f i) (hs i) (ht i) (he i) (ha i) (hb i)) x

theorem ordered_integral (x y : GNS.space R) :
    ⟪x, Pinch.ordered P f hs ht y⟫_ℂ =
      ∫ q, weight f q * ⟪x, factors (fun i => orbitOp (A i)) q y⟫_ℂ := by
  rw [ordered_integral_vector P f hs ht he ha hb, ← integral_inner (integrable_orbit f ha hb y)]
  exact integral_congr_ae (Eventually.of_forall fun _ => inner_smul_right _ _ _)

include hs ht in
theorem scalar_integral {z : Fin n → Tube.PointC} (hz : ∀ i, z i ∈ Tube.closed)
    (hg : ∀ i : Fin n, ∀ hi : i.val+1 < n,
      z i = Tube.timeAxis (vertical (t i + s ⟨i.val+1, hi⟩))) :
    scalar P f z = ∫ q, weight f q *
      ⟪GNS.vacuum R, factors (fun i => orbitOp (A i)) q (GNS.vacuum R)⟫_ℂ := by
  rw [ordered P f hs ht hz hg, ordered_integral P f hs ht he ha hb]

end StressTensor.IsingIII.RealTime.Word
end
