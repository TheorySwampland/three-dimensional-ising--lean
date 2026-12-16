module

public import UniqueCFT.Lattice.Report.Lift.Amplitude
public import UniqueCFT.Lattice.Report.Lift.Tangent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiating the physical update when the gain itself depends
on the perturbed row. Only its scalar derivative enters the result. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D Radial Response.Block
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Weight} {a : P.menu.A} {i : P.menu.I}
    {D : Step P n w a} {Δ β : ℝ} {K : Kernel P.menu.A}

@[simp] theorem perturb_zero (K : Kernel P.menu.A) (L : Direction P i) :
    perturb K L 0 = K := by
  have hp : Permitted K L 0 :=
    fun X b => by simpa only [zero_mul,add_zero] using! (K X).positive b
  funext X
  ext b
  rw [hp.mass,zero_mul,add_zero]

private theorem prod_linear {I : Type} [Fintype I] [DecidableEq I] (u v : I → ℝ) :
    HasDerivAt (fun z : ℝ => ∏ j, (u j+z*v j))
      (∑ j, v j * ∏ l ∈ Finset.univ.erase j, u l) 0 := by
  have h (j : I) : HasDerivAt (fun z : ℝ => u j+z*v j) (v j) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (u j))
  have ht := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun j _ => h j)
  simpa only [zero_mul,add_zero,smul_eq_mul,mul_comm (v _)] using ht

theorem response_deriv (L : Direction P D.slot) (hf : Floor K P.menu.floor)
    (hg : HasDerivAt (fun z => setting D μ (perturb K L z)) β 0)
    (Δ : ℝ) (b : P.menu.A) (X : TemperedField) :
    HasDerivAt (fun z => (step D μ Δ (perturb K L z) X).mass b)
      (response K L n D.positive Δ (setting D μ K) β b X) 0 := by
  let U (x : Table n P.menu.A) (j : Index n) :=
    (K (fineShift n D.positive Δ j X)).mass (x j)
  let V (x : Table n P.menu.A) (j : Index n) :=
    L.val (x j) (fineShift n D.positive Δ j X)
  let B (x : Table n P.menu.A) (r : ℝ) := (D.rule.block n r P.menu.mark x).mass b
  let q (z : ℝ) := setting D μ (perturb K L z)
  let F (z : ℝ) := ∑ x, (∏ j, (U x j+z*V x j)) * B x (q z)
  have hd : HasDerivAt F (response K L n D.positive Δ (setting D μ K) β b X) 0 := by
    rw [response_eq]
    unfold F
    apply HasDerivAt.fun_sum
    intro x _
    have hb : HasDerivAt (fun z => B x (q z)) (deriv (B x) (q 0) * β) 0 :=
      (block_differentiable (i := D.slot) n (q 0) b x).hasDerivAt.comp 0 hg
    have he : q 0 = setting D μ K := by simp [q]
    simpa only [zero_mul,add_zero,he,U,V,B] using! (prod_linear (U x) (V x)).fun_mul hb
  apply hd.congr_of_eventuallyEq
  filter_upwards [hf.small P.menu.pos L] with z hz
  simp only [F,B,U,V,q,step,after,Law.bind,Law.mean,product,Law.array,fineShift,hz.mass]

theorem response_along (L : Direction P D.slot) (hf : Floor K P.menu.floor)
    (hg : HasDerivAt (fun z => setting D μ (perturb K L z)) β 0)
    (hK : Fixed P D.slot μ n D.positive Δ K) (hi : Interior P D.slot n)
    (o : Option P.menu.A) (X : TemperedField) :
    HasDerivAt (fun z => (step D μ Δ (perturb K L z) X).mean (axis P o))
      ((responseDirection hK hi L (setting D μ K) β).along o X) 0 :=
  HasDerivAt.fun_sum fun b _ => (response_deriv L hf hg Δ b X).mul_const (axis P o b)

end UniqueCFT.Report.Lift
end
