module

public import UniqueCFT.Analysis.Rigidity.Ward.Velocity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The separated Ward equation in directional form. The real
underlying vector spaces may carry finite coefficient algebras. Slot
operations are written explicitly so that projection to a lower order
and its coefficient derivative have the same configuration variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config place)

abbrev Kernel (ι E V : Type*) := Config ι → (ι → E) → V

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def slot (L : E →L[ℝ] E) (v : ι → E) (i : ι) := Function.update v i (L (v i))

def drive (Y : Velocity) (D : E →L[ℝ] E) (K : Kernel ι E V)
    (x : Config ι) (v : ι → E) : V :=
  ∑ i, Y.scale (place x i) • (K x (slot D v i) - (3:ℝ) • K x v)

def Holds (Y : Velocity) (D : E →L[ℝ] E) (K : Kernel ι E V) (x : Config ι) : Prop :=
  ∀ v, HasDerivAt (fun t : ℝ => K (x+t • Y.motion x) v) (drive Y D K x v) 0

def WardLaw [Nontrivial ι] (D : E →L[ℝ] E) (K : Kernel ι E V) : Prop :=
  ∀ x ∈ (Profile.separation ι).region, ∀ Y : Velocity, Holds Y D K x

variable {D : E →L[ℝ] E} {Y : Velocity} {K : Kernel ι E V} {x : Config ι}

omit [DecidableEq ι] in
theorem line_deriv {f : Config ι → V} (hf : DifferentiableAt ℝ f x) (w : Config ι) :
    HasDerivAt (fun t : ℝ => f (x+t • w)) (fderiv ℝ f x w) 0 := by
  have ht := ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  rw [one_smul] at ht
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)

theorem holds_iff (hk : ∀ v, DifferentiableAt ℝ (fun z => K z v) x) :
    Holds Y D K x ↔
      ∀ v, fderiv ℝ (fun z => K z v) x (Y.motion x) = drive Y D K x v := by
  constructor
  · intro h v
    exact (line_deriv (hk v) _).unique (h v)
  intro h v
  exact (line_deriv (hk v) _).congr_deriv (h v)

theorem Holds.zero (h : Holds Y D K x) (hy : Y.motion x = 0) (v : ι → E) :
    drive Y D K x v = 0 := by
  have he := h v
  simp only [hy,smul_zero,add_zero] at he
  exact he.unique (hasDerivAt_const _ _)

end UniqueCFT.Rigidity.Ward
end
