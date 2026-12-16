module

public import UniqueCFT.Lattice.Report.Arc.PosteriorLimit
import Mathlib.Tactic.Linarith

/-! The finite posterior converges rapidly for each fixed localized
test on the entire fine lattice. The constants do not depend on
either the frozen or the observed exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Filter
open scoped Classical TensorProduct Topology

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {q : A ⊗[ℝ] Space P.menu.A} {T : Reading B n P.menu.A}
    (hu : Resampling.realPart B q ∈ D.inputs) (ht : T.Matches D q)
    (hc : Resampling.Compatible w a q) (ho : Odd n)

include D hu ht hc ho

theorem regular_rows : ∃ M : ℕ, ∀ l, Regular M (row w a q T l) := by
  have he : ∀ l, Estimate w a q T l := estimate w a q T
  obtain ⟨M,hM,h⟩ := level_decay w a q T hc ho he (base_screen D hu ht ho) B.order
  refine ⟨M,fun l => ⟨hM,row_local _ _ _ _ _,(he l).growth,h l ?_⟩⟩
  intro y hy
  rw [Null.Base.ideal,B.nil,Ideal.mem_bot] at hy
  rw [hy,map_zero]

theorem full_rapid (f : A ⊗[ℝ] ↥(localized P.menu.A)) (l : A →ₗ[ℝ] ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x e : Site → P.menu.A), (1+(j:ℝ))^p *
      |l (expect w a q T j x e (fun y => eval y f) - eval x (reverse w a q T f))| ≤ C := by
  induction f using TensorProduct.inductionOn with
  | tmul c f =>
    obtain ⟨_,hr⟩ := regular_rows D hu ht hc ho
    let L := l.comp (LinearMap.mulRight ℝ c)
    obtain ⟨r,C,hC,hb⟩ := (hr L).rapid_tail a p
    refine ⟨C * gauge r f,mul_nonneg hC (apply_nonneg _ _),fun j x e => ?_⟩
    have he := tendsto_nhds_unique ((hr L).row_tendsto a f x e)
      ((solved D hu ht hc ho).row_limit c f x e l)
    have hh := hb j x e f
    rw [he,row_expect] at hh
    simp only [L,LinearMap.comp_apply,LinearMap.mulRight_apply] at hh
    rw [mul_comm _ c,←expect_mul] at hh
    rw [map_sub]
    simpa only [eval_tmul,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one] using hh
  | add f g hf hg =>
    obtain ⟨C,hC,hf⟩ := hf
    obtain ⟨E,hE,hg⟩ := hg
    refine ⟨C+E,add_nonneg hC hE,fun j x e => ?_⟩
    simp only [map_add,expect_add]
    rw [add_sub_add_comm,map_add]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (hf _ _ _) (hg _ _ _)

end UniqueCFT.Report.Arc.Posterior
end

