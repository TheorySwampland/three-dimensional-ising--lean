module

public import NonzeroQFT.OSSymmetry

import Mathlib.Analysis.LocallyConvex.Separation
import NonzeroQFT.OSTensorPower

/-! Real Schwartz tensor determination implies complex Schwartz tensor density. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom
open scoped BigOperators

/-- For each positive number of insertions, a real continuous linear functional is zero
if it vanishes on the external products of real one-point tests. -/
def RealSchwartzTensorDetermining : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : SchwartzMap (Config 2 n) ℝ →L[ℝ] ℝ),
    (∀ (f : Fin n → RealTest) (t : SchwartzMap (Config 2 n) ℝ),
      (∀ x, t x = ∏ i, f i (x i)) → A t = 0) → A = 0

private theorem realTensorDetermines (hreal : RealSchwartzTensorDetermining) (n : ℕ)
    (A : SchwartzMap (Config 2 n) ℝ →L[ℝ] ℝ)
    (hA : ∀ (f : Fin n → RealTest) (t : SchwartzMap (Config 2 n) ℝ),
      (∀ x, t x = ∏ i, f i (x i)) → A t = 0) : A = 0 := by
  by_cases hn : 0 < n
  · exact hreal n hn A hA
  obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
  obtain ⟨unitTest, htensor⟩ := exists_realSchwartzTensor 0 (fun _ => 0)
  have hunit : A unitTest = 0 := hA (fun _ => 0) unitTest htensor
  apply ContinuousLinearMap.ext
  intro t
  have ht : t = t 0 • unitTest := by
    apply SchwartzMap.ext
    intro x
    rw [smul_apply, htensor, Finset.prod_of_isEmpty, smul_eq_mul, mul_one]
    rw [Subsingleton.elim x (0 : Config 2 0)]
  calc
    A t = A (t 0 • unitTest) := congrArg A ht
    _ = (0 : SchwartzMap (Config 2 0) ℝ →L[ℝ] ℝ) t := by simp [hunit]

private theorem complexTensorDetermines (hreal : RealSchwartzTensorDetermining) (n : ℕ)
    (A : Test 2 n →L[ℂ] ℂ) (hA : ∀ (f : Fin n → RealTest) (t : Test 2 n),
      IsRealTensor f t → A t = 0) : A = 0 := by
  let embed : SchwartzMap (Config 2 n) ℝ →L[ℝ] Test 2 n := SchwartzMap.postcompCLM Complex.ofRealCLM
  let AReal := (A.restrictScalars ℝ).comp embed
  have hz (t : SchwartzMap (Config 2 n) ℝ) : A (embed t) = 0 := by
    have hvanish (f : Fin n → RealTest) (u : SchwartzMap (Config 2 n) ℝ)
        (hu : ∀ x, u x = ∏ i, f i (x i)) : A (embed u) = 0 :=
      hA f (embed u) fun x => congrArg Complex.ofReal (hu x)
    have hre : Complex.reCLM.comp AReal = 0 := realTensorDetermines hreal n _ fun f u hu => by
      change (A (embed u)).re = 0
      simp [hvanish f u hu]
    have him : Complex.imCLM.comp AReal = 0 := realTensorDetermines hreal n _ fun f u hu => by
      change (A (embed u)).im = 0
      simp [hvanish f u hu]
    exact Complex.ext (DFunLike.congr_fun hre t) (DFunLike.congr_fun him t)
  apply ContinuousLinearMap.ext
  intro t
  have ht : t = embed (t.postcompCLM Complex.reCLM) +
      Complex.I • embed (t.postcompCLM Complex.imCLM) := by
    apply SchwartzMap.ext
    intro x
    change t x = (t x).re + Complex.I * (t x).im
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [ht, map_add, map_smul, hz, hz]
  simp

/-- Real determination yields density of the complex span by complexification and
geometric Hahn–Banach separation. -/
theorem schwartzTensorDensity_of_realDetermining (hreal : RealSchwartzTensorDetermining) :
    SchwartzTensorDensity := by
  intro n t
  let S : Submodule ℂ (Test 2 n) := Submodule.span ℂ
    {t : Test 2 n | ∃ f : Fin n → RealTest, IsRealTensor f t}
  let C := S.topologicalClosure
  change t ∈ C
  by_contra ht
  have hconv : Convex ℝ (C : Set (Test 2 n)) := (C.restrictScalars ℝ).convex
  obtain ⟨A, b, hbound, hsep⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv S.isClosed_topologicalClosure ht
  have hzero : A = 0 := complexTensorDetermines hreal n A fun f u hu => by
    have huC : u ∈ C := S.le_topologicalClosure (Submodule.subset_span ⟨f, hu⟩)
    by_contra hne
    have hb := hbound ((b + 1) • ((A u)⁻¹ • u)) (C.smul_mem _ (C.smul_mem _ huC))
    have hbad : (1 : ℝ) < 0 := by simpa [map_smul, smul_eq_mul, inv_mul_cancel₀ hne] using hb
    exact (not_lt_of_ge zero_le_one) hbad
  have hb := hbound 0 C.zero_mem
  simp [hzero] at hb hsep
  exact (lt_asymm hb hsep)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
