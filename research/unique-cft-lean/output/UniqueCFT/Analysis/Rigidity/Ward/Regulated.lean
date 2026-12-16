module

public import UniqueCFT.Analysis.Rigidity.Ward.Slots
public import UniqueCFT.Analysis.Rigidity.Profile.Exterior
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A once-regulated integral with an extra insertion at the new
mark. The annulus flux uses the velocity at the inserted mark minus
the velocity at the centre of its moving hole. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config extend place exterior)
open MeasureTheory

variable {ι E V : Type*}

def extendSlots (v : ι → E) (w : E) : Option ι → E := fun i => i.elim w v

@[simp] theorem extendSlots_none (v : ι → E) (w : E) : extendSlots v w none = w := rfl

@[simp] theorem extendSlots_some (v : ι → E) (w : E) (i : ι) : extendSlots v w (some i) = v i := rfl

variable [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

def integrand (χ : Position → ℝ) (ε : ℝ) (K : Kernel (Option ι) E V)
    (w : E) (x : Config ι) (v : ι → E) (z : Position) :=
  exterior χ x ε z • K (extend x z) (extendSlots v w)

def regulated (χ : Position → ℝ) (ε : ℝ) (K : Kernel (Option ι) E V) (w : E) : Kernel ι E V :=
  fun x v => ∫ z, integrand χ ε K w x v z

def fluxTerm (Y : Velocity) (χ : Position → ℝ) (ε : ℝ) (K : Kernel (Option ι) E V)
    (w : E) (x : Config ι) (v : ι → E) (i : ι) (z : Position) :=
  fderiv ℝ χ (ε⁻¹ • (z-place x i)) (ε⁻¹ • (Y.field z-Y.field (place x i))) •
    K (extend x z) (extendSlots v w)

def annulusFlux (Y : Velocity) (χ : Position → ℝ) (ε : ℝ) (K : Kernel (Option ι) E V)
    (w : E) (x : Config ι) (v : ι → E) (i : ι) :=
  ∫ z, fluxTerm Y χ ε K w x v i z

def clipped (χ ζ : Position → ℝ) (ε S : ℝ) (K : Kernel (Option ι) E V)
    (w : E) (x : Config ι) (v : ι → E) (z : Position) :=
  ζ (S⁻¹ • z) • integrand χ ε K w x v z

def insideIntegral (χ ζ : Position → ℝ) (ε S : ℝ) (K : Kernel (Option ι) E V) (w : E) :
    Kernel ι E V := fun x v => ∫ z, clipped χ ζ ε S K w x v z

def outerTerm (Y : Velocity) (χ ζ : Position → ℝ) (ε S : ℝ) (K : Kernel (Option ι) E V)
    (w : E) (x : Config ι) (v : ι → E) (z : Position) :=
  fderiv ℝ ζ (S⁻¹ • z) (S⁻¹ • Y.field z) • integrand χ ε K w x v z

end UniqueCFT.Rigidity.Ward
end
