module

public import UniqueCFT.Lattice.Report.Null.Resampling.Leading
public import UniqueCFT.Lattice.Report.Null.Resampling.Actual
public import UniqueCFT.Lattice.Report.Null.Resampling.Estimate
public import UniqueCFT.Lattice.Report.Null.Invisible

/-! The actual finite-algebra conditional expectation preserves rapid
sequences. On the real fiber, invisibility is exactly rapid decay in
all spatial seminorms, even though its definition tests only values. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Instrument TensorProduct Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [Fintype Y] (B : Base A) (w : Weight)

theorem regular (a : Y) (q : A ⊗[ℝ] Space Y) : RegularFamily (mass B w a q) := by
  intro l
  obtain ⟨_,_,hc,he⟩ := estimate B w a q l
  exact ⟨_,_,_,row_control B w a q l hc he⟩

def project (a : Y) (q : A ⊗[ℝ] Space Y) :
    ℕ → Module.End A (A ⊗[ℝ] ↥(localized Y)) :=
  (regular B w a q).operator

def baseProject (a : Y) (q : A ⊗[ℝ] Space Y) :
    ℕ → Module.End ℝ ↥(localized Y) :=
  (regular B w a q).realMap B

theorem project_apply (a : Y) (q : A ⊗[ℝ] Space Y)
    (k : ℕ) (f : A ⊗[ℝ] ↥(localized Y)) (x : Site → Y) :
    eval x (project B w a q k f) =
      ∑ z, mass B w a q k x z * eval (overwrite (box k) x z) f :=
  (regular B w a q).eval_operator k f x

theorem project_preserves (a : Y) (q : A ⊗[ℝ] Space Y) :
    ((localRapid Y).tensor A).Preserves (project B w a q) :=
  (regular B w a q).preserves

theorem project_small (a : Y) (q : A ⊗[ℝ] Space Y) (k : ℕ) :
    B.Small 1 (project B w a q k - Rapid.extend A (baseProject B w a q) k) :=
  (regular B w a q).leading B k

theorem project_bound (a : Y) (q : A ⊗[ℝ] Space Y) (l : A →ₗ[ℝ] ℝ) (c : A) (p : ℕ) :
    ∃ d : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : ℕ) (f : ↥(localized Y)),
      gauge p (coefficient l (project B w a q k (c ⊗ₜ[ℝ] f))) ≤
        D * (1+(k:ℝ))^d * gauge d f :=
  (regular B w a q).polynomial l c p

variable {ν : CriticalState} {p₀ : NormalizationTest} {P : Protocol ν p₀}
    (a : P.menu.A) (q : A ⊗[ℝ] Space P.menu.A)

theorem base_apply (hu : realPart B q ∈ P.states w a) (k : ℕ)
    (f : ↥(localized P.menu.A)) (x : Site → P.menu.A) :
    (baseProject B w a q k f).val x =
      resample (kernel w (realPart B q)) a (box k) f.val x := by
  rw [baseProject,RegularFamily.real_apply,resample_apply,Law.mean]
  exact Finset.sum_congr rfl fun z _ => by rw [residue_mass,p_actual B w a q hu]

theorem base_invisible [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hu : realPart B q ∈ P.states w a) (f : ↥(localized P.menu.A)) :
    f ∈ (localRapid P.menu.A).kernel (baseProject B w a q) ↔
      f.val ∈ invisible (kernel w (realPart B q)) a := by
  have hh (k x) : action (row B w a q B.residue.toLinearMap) k f.val x =
      resample (kernel w (realPart B q)) a (box k) f.val x := base_apply B w a q hu k f x
  have hr : RegularRow (row B w a q B.residue.toLinearMap) :=
    regular B w a q B.residue.toLinearMap
  rw [invisible_iff,and_iff_right (localized_continuous f.property)]
  have he := hr.kernel_iff f
  simp only [hh] at he
  exact he

end UniqueCFT.Report.Null.Resampling
end
