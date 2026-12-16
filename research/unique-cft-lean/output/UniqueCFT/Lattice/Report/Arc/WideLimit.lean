module

public import UniqueCFT.Lattice.Report.Arc.WideTransfer
public import UniqueCFT.Lattice.Report.Arc.PosteriorFull

/-! The extra shell in the trial volume does not change the limiting
posterior. Uniform rapid estimates hold in the same range of inner
radii as for the aligned posterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial Filter
open scoped Classical TensorProduct Topology

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {q : A ⊗[ℝ] Space P.menu.A} {T : Reading B n P.menu.A}
    (hu : Resampling.realPart B q ∈ D.inputs) (ht : T.Matches D q)
    (hc : Resampling.Compatible w a q) (ho : Odd n)

include D hu ht hc ho

theorem rapid :
    ∃ M : ℕ, 0 < M ∧ ∀ (l : A →ₗ[ℝ] ℝ) (p : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ j m : ℕ, M*(m+1) ≤ j → ∀ (x e : Site → P.menu.A) (f : ↥(localized P.menu.A)),
      Reads (box m) f.val → (∀ y, |f.val y| ≤ 1) → (1+(j:ℝ))^p *
        |l (expect w a q T j x e (fun y => algebraMap ℝ A (f.val y)) -
          eval x (Posterior.reverse w a q T (1 ⊗ₜ[ℝ] f)))| ≤ C := by
  obtain ⟨M,hM,h⟩ := Posterior.rapid D hu ht hc ho
  let R (j : ℕ) (F : (Site → P.menu.A) → A) (c : A) :=
    ∃ (m : ℕ) (x : Site → P.menu.A) (f : ↥(localized P.menu.A)), M*(m+1) ≤ j ∧
      Reads (box m) f.val ∧ (∀ y, |f.val y| ≤ 1) ∧
      F = (fun v => Posterior.expect w a q T j x v (fun y => algebraMap ℝ A (f.val y))) ∧
      c = eval x (Posterior.reverse w a q T (1 ⊗ₜ[ℝ] f))
  have hr : UniformError R := by
    intro l p
    obtain ⟨C,hC,he⟩ := h l p
    refine ⟨C,hC,?_⟩
    rintro j _ _ ⟨m,x,f,hm,hf,hb,rfl,rfl⟩ e
    exact he j m hm x e f hf hb
  refine ⟨M,hM,fun l p => ?_⟩
  obtain ⟨C,hC,he⟩ := uniform_expect w a q T hr l p
  refine ⟨C,hC,fun j m hj x e f hf hb => ?_⟩
  rw [expect_aligned w a q T hc]
  exact he j _ _ ⟨m,x,f,hj,hf,hb,rfl,rfl⟩ x e

theorem full_rapid (f : A ⊗[ℝ] ↥(localized P.menu.A)) (l : A →ₗ[ℝ] ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x e : Site → P.menu.A), (1+(j:ℝ))^p *
      |l (expect w a q T j x e (fun y => eval y f) - eval x (Posterior.reverse w a q T f))| ≤ C := by
  let R (j : ℕ) (F : (Site → P.menu.A) → A) (c : A) :=
    ∃ x, F = (fun v => Posterior.expect w a q T j x v (fun y => eval y f)) ∧
      c = eval x (Posterior.reverse w a q T f)
  have hr : UniformError R := by
    intro r d
    obtain ⟨C,hC,he⟩ := Posterior.full_rapid D hu ht hc ho f r d
    refine ⟨C,hC,?_⟩
    rintro j _ _ ⟨x,rfl,rfl⟩ e
    exact he j x e
  obtain ⟨C,hC,he⟩ := uniform_expect w a q T hr l p
  refine ⟨C,hC,fun j x e => ?_⟩
  rw [expect_aligned w a q T hc]
  exact he j _ _ ⟨x,rfl,rfl⟩ x e

theorem limit (f : A ⊗[ℝ] ↥(localized P.menu.A)) (x e : Site → P.menu.A) (l : A →ₗ[ℝ] ℝ) :
    Tendsto (fun j => l (expect w a q T j x e (fun y => eval y f))) atTop
      (𝓝 (l (eval x (Posterior.reverse w a q T f)))) := by
  obtain ⟨C,_,hh⟩ := full_rapid D hu ht hc ho f l 1
  have hl := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  rw [mul_zero] at hl
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hl
  rw [Real.dist_eq,←map_sub,←mul_div_assoc,mul_one,le_div_iff₀' (by positivity),add_comm (j:ℝ)]
  simpa only [pow_one] using hh j x e


end UniqueCFT.Report.Arc.Wide
end

