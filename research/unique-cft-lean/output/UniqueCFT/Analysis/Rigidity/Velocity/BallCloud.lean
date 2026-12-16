module

public import UniqueCFT.Analysis.Rigidity.Velocity.BallMotion
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Abel

/-! Write sample points as x + r(qᵢ + δᵢ), with a fixed profile q
and small errors δ. The common rate of r gives the affine part of
their velocities. Only the velocities of the errors remain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Filter Set
open scoped Topology RealInnerProductSpace Classical

abbrev Cloud (E ι : Type*) := (E × ℝ) × (ι → E)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {F : E → ℝ} {C ε r : ℝ} {x y : E}

def Center (F : E → ℝ) (C : ℝ) (x : E) (b : E × ℝ) : Prop :=
  Motion F C x b.1 ∧ b.2 ∈ Icc (1:ℝ) C

def Fitted (F : E → ℝ) (C ε r : ℝ) (x y : E) (b : E × ℝ) : Prop :=
  ∃ w : E, Motion F C y w ∧ Motion F C (y-x) (w-b.1) ∧
    ‖w-b.1+b.2 • (y-x)‖ ≤ ε*r

def Fits (F : E → ℝ) (C ε r : ℝ) (x : E) (q : ι → E) : Prop :=
  ∃ b : E × ℝ, Center F C x b ∧ ∀ i, Fitted F C ε r x (x+r • q i) b

omit [Fintype ι] in
theorem Fits.mono {q : ι → E} {D : ℝ} (h : Fits F C ε r x q) (hd : C ≤ D) :
    Fits F D ε r x q := by
  obtain ⟨b,⟨h₁,h₂,h₃⟩,hf⟩ := h
  refine ⟨b,⟨h₁.mono hd,h₂,h₃.trans hd⟩,fun i => ?_⟩
  obtain ⟨w,hw,he,hb⟩ := hf i
  exact ⟨w,hw.mono hd,he.mono hd,hb⟩

def center : Cloud E ι →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.fst _ _ _)

def radius : Cloud E ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.fst _ _ _)

def perturb (i : ι) : Cloud E ι →L[ℝ] E :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd _ _ _)

def offset (q : ι → E) (i : ι) (z : Cloud E ι) := z.1.2 • (q i + z.2 i)

def feature (q : ι → E) : Option (ι × Option Bool) → Cloud E ι → E
  | none => center
  | some (i,none) => perturb i
  | some (i,some false) => offset q i
  | some (i,some true) => fun z => z.1.1 + offset q i z

theorem feature_analytic (q : ι → E) :
    ∀ j, AnalyticAt ℝ (feature q j) 0 := by
  have h (i) : AnalyticAt ℝ (offset q i) 0 :=
    ((radius (E := E) (ι := ι)).analyticAt 0).smul (analyticAt_const.add ((perturb (E := E) i).analyticAt 0))
  rintro (_|⟨i,_|(_|_)⟩)
  · exact (center (E := E) (ι := ι)).analyticAt 0
  · exact (perturb (E := E) i).analyticAt 0
  · exact h i
  exact ((center (E := E) (ι := ι)).analyticAt 0).add (h i)

omit [Fintype ι] in
theorem feature_zero (q : ι → E) : ∀ j, feature q j 0 = 0 := by
  rintro (_|⟨i,_|(_|_)⟩) <;> simp [feature,offset]

theorem offset_derivative (q : ι → E) (i : ι) (z v : Cloud E ι) :
    fderiv ℝ (offset q i) z v = z.1.2 • v.2 i + v.1.2 • (q i + z.2 i) := by
  have h : HasFDerivAt (fun y : Cloud E ι => q i + y.2 i) (perturb i) z :=
    (perturb i).hasFDerivAt.const_add (q i)
  have hh := (radius (E := E) (ι := ι)).hasFDerivAt.smul h
  change fderiv ℝ (⇑(radius (E := E) (ι := ι)) • (fun y : Cloud E ι => q i + y.2 i)) z v = _
  rw [hh.fderiv]
  rfl

theorem position_derivative (q : ι → E) (i : ι) (z v : Cloud E ι) :
    fderiv ℝ (feature q (some (i,some true))) z v = v.1.1 + fderiv ℝ (offset q i) z v := by
  have h : DifferentiableAt ℝ (offset q i) z :=
    (radius (E := E) (ι := ι)).differentiableAt.smul ((perturb (E := E) i).differentiableAt.const_add (q i))
  have hh := (center (E := E) (ι := ι)).hasFDerivAt.add h.hasFDerivAt
  change fderiv ℝ ((⇑(center (E := E) (ι := ι)) : Cloud E ι → E) + offset q i) z v = _
  rw [hh.fderiv]
  rfl

end UniqueCFT.Rigidity.Velocity.Ball
end
