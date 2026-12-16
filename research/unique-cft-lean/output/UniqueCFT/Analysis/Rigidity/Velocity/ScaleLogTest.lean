module

public import UniqueCFT.Analysis.Rigidity.Velocity.Ratio
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar tests for the exact relation between two radii and
the variable representing their ratio in a fixed chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set
open scoped Classical

variable {I W : Type*} [Fintype I] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C a b c t : ℝ} {A B D : W →L[ℝ] ℝ} {z v : W}

def radiusTest (A B D : W →L[ℝ] ℝ) (c : ℝ) (z : W) := A z - (c+D z)*B z

theorem radiusTest_analytic (A B D : W →L[ℝ] ℝ) (c : ℝ) :
    AnalyticAt ℝ (radiusTest A B D c) 0 ∧ radiusTest A B D c 0 = 0 := by
  have h : AnalyticAt ℝ (fun z => c+D z) 0 := analyticAt_const.add (D.analyticAt _)
  exact ⟨(A.analyticAt _).sub (h.mul (B.analyticAt _)),by simp [radiusTest]⟩

theorem radiusTest_derivative (A B D : W →L[ℝ] ℝ) (c : ℝ) (z v : W) :
    fderiv ℝ (radiusTest A B D c) z v = A v - ((c+D z)*B v + D v*B z) := by
  have hd : HasFDerivAt (fun y => c+D y) D z := D.hasFDerivAt.const_add c
  have h := A.hasFDerivAt.sub (hd.mul B.hasFDerivAt)
  change fderiv ℝ (⇑A - (fun y => c+D y)*⇑B) z v = _
  rw [h.fderiv]
  simp only [sub_apply,add_apply,smul_apply,
    smul_eq_mul]
  ring

theorem radiusTest_rates (ha : A v = -a*A z) (hb : B v = -b*B z)
    (hd : 0 < B z) (hr : t * B z = A z) (hc : D z = t-c)
    (hv : ∃ k ∈ Icc (1:ℝ) C, D v = -k*D z)
    (hf : ∃ k ∈ Icc (1:ℝ) C,
      fderiv ℝ (radiusTest A B D c) z v = -k*radiusTest A B D c z) :
    ∃ k ∈ Icc (1:ℝ) C, (a-b)*t = k*(t-c) := by
  obtain ⟨k,hk,hk'⟩ := hv
  obtain ⟨_,_,ht⟩ := hf
  have hz : radiusTest A B D c z = 0 := by rw [radiusTest,hc,add_sub_cancel,hr,sub_self]
  rw [hz,mul_zero,radiusTest_derivative,ha,hb,hk',hc,← hr] at ht
  refine ⟨k,hk,mul_right_cancel₀ hd.ne' ?_⟩
  linarith only [ht]

def radiusTests (L : I → W →L[ℝ] ℝ) (D : I × I → W →L[ℝ] ℝ)
    (c : I × I → ℝ) : Finset (W → ℝ) :=
  Finset.univ.image (fun a => ⇑(D a)) ∪
    Finset.univ.image (fun a : I × I => radiusTest (L a.1) (L a.2) (D a) (c a))

theorem radiusTests_analytic (L : I → W →L[ℝ] ℝ) (D : I × I → W →L[ℝ] ℝ)
    (c : I × I → ℝ) :
    ∀ f ∈ radiusTests L D c, AnalyticAt ℝ f 0 ∧ f 0 = 0 := by
  intro f hf
  rcases Finset.mem_union.mp hf with h|h
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(D a).analyticAt _,map_zero _⟩
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  exact radiusTest_analytic _ _ _ _

theorem radiusTests_rates {L : I → W →L[ℝ] ℝ} {D : I × I → W →L[ℝ] ℝ}
    {c : I × I → ℝ} (i j : I)
    (ha : L i v = -a*L i z) (hb : L j v = -b*L j z)
    (hd : 0 < L j z) (hr : t * L j z = L i z) (hc : D (i,j) z = t-c (i,j))
    (hf : ∀ f ∈ radiusTests L D c, ∃ k ∈ Icc (1:ℝ) C, fderiv ℝ f z v = -k*f z) :
    ∃ k ∈ Icc (1:ℝ) C, (a-b)*t = k*(t-c (i,j)) := by
  have h := hf _ (Finset.mem_union_left _ (Finset.mem_image_of_mem
    (fun p => ⇑(D p)) (Finset.mem_univ (i,j))))
  rw [(D (i,j)).hasFDerivAt.fderiv] at h
  exact radiusTest_rates ha hb hd hr hc h
    (hf _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : I × I => radiusTest (L p.1) (L p.2) (D p) (c p)) (Finset.mem_univ (i,j)))))

end UniqueCFT.Rigidity.Velocity.Ball
end
