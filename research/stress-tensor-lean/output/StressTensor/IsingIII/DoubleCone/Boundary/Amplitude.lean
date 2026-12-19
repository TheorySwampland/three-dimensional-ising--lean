module

public import StressTensor.IsingIII.DoubleCone.Boundary.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A common compact support is preserved by every differentiation used
in the boundary integral. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Boundary

open Filter Set MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Config 2 n)} {b e s : ℝ} {Z : Param n → ComplexConfig 2 n}
    {F : ComplexConfig 2 n → ℂ}

namespace Amplitude

def mul (A : Amplitude K b) {c : Param n → ℂ} (hc : Regular K b c) : Amplitude K b where
  val p := c p * A.val p
  smooth p hp := (hc p hp).mul (A.smooth p hp)
  support p hp := by rw [A.support p hp, mul_zero]

def sub (A B : Amplitude K b) : Amplitude K b where
  val p := A.val p - B.val p
  smooth p hp := (A.smooth p hp).sub (B.smooth p hp)
  support p hp := by rw [A.support p hp, B.support p hp, sub_zero]

def sum {ι : Type*} [Fintype ι] (f : ι → Amplitude K b) : Amplitude K b where
  val p := ∑ i, (f i).val p
  smooth p hp := ContDiffAt.sum fun i _ => (f i).smooth p hp
  support p hp := Finset.sum_eq_zero fun i _ => (f i).support p hp

theorem outside (A : Amplitude K b) (hK : IsCompact K) (p : Param n) (hp : p.2.2 ∉ K) :
    A.val =ᶠ[𝓝 p] 0 := by
  have hc : Continuous (fun q : Param n => q.2.2) := continuous_snd.comp continuous_snd
  filter_upwards [(hK.isClosed.isOpen_compl.preimage hc).mem_nhds hp] with q hq
  exact A.support q hq

def diff (A : Amplitude K b) (hK : IsCompact K) (v : Param n) : Amplitude K b where
  val p := fderiv ℝ A.val p v
  smooth p hp := ((A.smooth p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  support p hp := by
    rw [(A.outside hK p hp).fderiv_eq]
    simp

theorem varies_one (A : Amplitude K b) (hK : IsCompact K) (v : Param n) :
    Varies A v (fun _ => 1) :=
  ⟨A.diff hK v, fun p _ => by rw [Complex.ofReal_one, one_mul]; rfl⟩

theorem slice (A : Amplitude K b) (hK : IsCompact K)
    (he : e ∈ Icc 0 b) (hs : s ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ 1 (fun x => A.val (e, s, x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have ha : ContDiffAt ℝ 1 A.val (e, s, x) := by
    by_cases hx : x ∈ K
    · exact (A.smooth _ ⟨he, hs, hx⟩).of_le (by simp)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (A.outside hK _ hx)
  exact ha.comp x (f := fun y => (e, s, y)) (by fun_prop)

end Amplitude

/-- Real coordinate differentiation of a fixed parameter slice. -/
theorem slice_deriv {A : Param n → ℂ} {x : Config 2 n}
    (hA : DifferentiableAt ℝ A (e, s, x)) (i : Index n) :
    fderiv ℝ (fun y => A (e, s, y)) x (axis i) = fderiv ℝ A (e, s, x) (along i) := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) e x).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  exact DFunLike.congr_fun (hA.hasFDerivAt.comp x hd).fderiv (axis i)

#check @Amplitude.mul
#print axioms Amplitude.mul
#check @Amplitude.sub
#print axioms Amplitude.sub
#check @Amplitude.sum
#print axioms Amplitude.sum
#check @Amplitude.diff
#print axioms Amplitude.diff
#check @Amplitude.varies_one
#print axioms Amplitude.varies_one
#check @Amplitude.slice
#print axioms Amplitude.slice
#check @slice_deriv
#print axioms slice_deriv

end StressTensor.IsingIII.DoubleCone.Boundary
end
