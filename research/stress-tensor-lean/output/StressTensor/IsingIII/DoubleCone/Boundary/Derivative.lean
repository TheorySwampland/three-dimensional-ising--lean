module

public import StressTensor.IsingIII.DoubleCone.Boundary.Transfer
public import StressTensor.IsingIII.DoubleCone.Boundary.Parameter
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Differentiation of the compact pairing recycles the same holomorphic
kernel with a new smooth amplitude, uniformly through height zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Boundary

open Filter Set MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Config 2 n)} {b e s : ℝ} {Z : Param n → ComplexConfig 2 n}
    {F : ComplexConfig 2 n → ℂ}

variable {H : Param n → ℂ} {v : Param n} {r : ℝ → ℝ → ℝ}
    {c : Index n → Param n → ℂ}

def response (hK : IsCompact K) (A B : Amplitude K b) (hc : ∀ i, Regular K b (c i)) :
    Amplitude K b :=
  B.sub (.sum fun i => (A.mul (hc i)).diff hK (along i))

theorem response_eq (hK : IsCompact K) (he : e ∈ Ioc 0 b) (hs : s ∈ Icc (0 : ℝ) 1)
    (hH : ∀ p ∈ interiorBox K b, ContDiffAt ℝ 1 H p) (A B : Amplitude K b)
    (hc : ∀ i, Regular K b (c i)) :
    (∫ x, ((∑ i, c i (e,s,x) * fderiv ℝ H (e,s,x) (along i)) * A.val (e,s,x) +
      H (e,s,x) * B.val (e,s,x))) =
      ∫ x, H (e,s,x) * (response hK A B hc).val (e,s,x) := by
  let D (i : Index n) := A.mul (hc i)
  let dD (i : Index n) := (D i).diff hK (along i)
  let U (i : Index n) (x : Config 2 n) := fderiv ℝ H (e,s,x) (along i) * (D i).val (e,s,x)
  let V (i : Index n) (x : Config 2 n) := H (e,s,x) * (dD i).val (e,s,x)
  have hu (i : Index n) : Integrable (U i) volume := (coordinate_parts hK he hs hH (D i) i).1
  have hv (i : Index n) : Integrable (V i) volume := slice_integrable hK he hs hH (dD i)
  have heq (i : Index n) : (∫ x, U i x) = -(∫ x, V i x) :=
    (coordinate_parts hK he hs hH (D i) i).2
  have hu' (x : Config 2 n) :
      (∑ i, c i (e,s,x) * fderiv ℝ H (e,s,x) (along i)) * A.val (e,s,x) = ∑ i, U i x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = _ * (c i (e,s,x) * A.val (e,s,x))
    ring
  have hv' (x : Config 2 n) :
      H (e,s,x) * (response hK A B hc).val (e,s,x) =
        H (e,s,x) * B.val (e,s,x) - ∑ i, V i x := by
    change H (e,s,x) * (B.val (e,s,x) - ∑ i, (dD i).val (e,s,x)) = _
    rw [mul_sub, Finset.mul_sum]
  have hb := slice_integrable hK he hs hH B
  simp only [hu', hv']
  rw [integral_add (integrable_finsetSum _ (fun i _ => hu i)) hb,
    integral_sub hb (integrable_finsetSum _ (fun i _ => hv i)),
    integral_finsetSum _ (fun i _ => hu i), integral_finsetSum _ (fun i _ => hv i)]
  simp only [heq, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]

/-- The response is independent of the height, interpolation time and
choice of differentiable curve realizing the specified parameter direction. -/
theorem pairing_derivative (hK : IsCompact K) (hZ : Regular K b Z)
    (hF : ∀ p ∈ interiorBox K b, ContDiffAt ℂ 1 F (Z p)) (A : Amplitude K b)
    (hl : Lift Z K b v (fun p => r p.1 p.2.1))
    (ha : Varies A v (fun p => r p.1 p.2.1)) :
    ∃ B : Amplitude K b, ∀ (u w : ℝ → ℝ) (t : ℝ), u t ∈ Ioc 0 b → w t ∈ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ 1 u t → ContDiffAt ℝ 1 w t →
      (∀ x, HasDerivAt (fun q => (u q, w q, x)) v t) →
      HasDerivAt (fun q => pairing Z F A (u q) (w q)) (r (u t) (w t) • pairing Z F B (u t) (w t)) t := by
  obtain ⟨c, hc, hl⟩ := hl
  obtain ⟨B, ha⟩ := ha
  let H := F ∘ Z
  have hH (p) (hp : p ∈ interiorBox K b) : ContDiffAt ℝ 1 H p :=
    ((hF p hp).restrict_scalars ℝ).comp p ((hZ p (interior_subset K b hp)).of_le (by simp))
  refine ⟨response hK A B hc, ?_⟩
  intro u w t he hs hu hw hv
  let f (q : ℝ) (x : Config 2 n) := H (u q, w q, x) * A.val (u q, w q, x)
  have hsupp (q : ℝ) (x : Config 2 n) (hx : x ∉ K) : f q x = 0 :=
    mul_eq_zero_of_right _ (A.support _ hx)
  have hd (x : Config 2 n) (hx : x ∈ K) :
      ContDiffAt ℝ 1 (Function.uncurry f) (t,x) := by
    have hp : (u t,w t,x) ∈ interiorBox K b := ⟨he,hs,hx⟩
    have hg : ContDiffAt ℝ 1 (fun q : ℝ × Config 2 n => (u q.1,w q.1,q.2)) (t,x) :=
      (hu.comp (t,x) contDiffAt_fst).prodMk
        ((hw.comp (t,x) contDiffAt_fst).prodMk contDiffAt_snd)
    exact ((hH _ hp).mul ((A.smooth _ (interior_subset _ _ hp)).of_le (by simp))).comp
      (t,x) (f := fun q => (u q.1,w q.1,q.2)) hg
  apply (parameter_integral_on hK hsupp hd).congr_deriv
  change _ = r (u t) (w t) • ∫ x, H (u t,w t,x) * (response hK A B hc).val (u t,w t,x)
  rw [← response_eq hK he hs hH A B hc, ← integral_smul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · let p := (u t,w t,x)
    have hp : p ∈ interiorBox K b := ⟨he,hs,hx⟩
    have hp' := interior_subset _ _ hp
    let q := fun s => (u s,w s,x)
    have hh : HasDerivAt (fun s => H (q s)) (fderiv ℝ H p v) t :=
      HasFDerivAt.comp_hasDerivAt (f := q) (l := H) t
        ((hH p hp).differentiableAt one_ne_zero).hasFDerivAt (hv x)
    have hh' : HasDerivAt (fun s => A.val (q s)) (fderiv ℝ A.val p v) t :=
      HasFDerivAt.comp_hasDerivAt (f := q) (l := A.val) t
        ((A.smooth p hp').differentiableAt (by simp)).hasFDerivAt (hv x)
    have hg := lifted_chain (v := v) (r := fun y => r y.1 y.2.1) (c := c)
      p ((hZ p hp').differentiableAt (by simp)) ((hF p hp).differentiableAt one_ne_zero) (hl p hp')
    change fderiv ℝ H p v = _ at hg
    change deriv (fun s => H (q s) * A.val (q s)) t =
      r (u t) (w t) • ((∑ i, c i p * fderiv ℝ H p (along i)) * A.val p + H p * B.val p)
    rw [(hh.fun_mul hh').deriv, hg, ha p hp', Complex.real_smul]
    dsimp only [q, p, H, Function.comp_apply]
    ring
  · have hz (q : ℝ) : f q x = 0 := hsupp q x hx
    simp only [hz, deriv_const', A.support (u t,w t,x) hx, B.support (u t,w t,x) hx,
      mul_zero, add_zero, smul_zero]

#check @response
#print axioms response
#check @response_eq
#print axioms response_eq
#check @pairing_derivative
#print axioms pairing_derivative

end StressTensor.IsingIII.DoubleCone.Boundary
end
