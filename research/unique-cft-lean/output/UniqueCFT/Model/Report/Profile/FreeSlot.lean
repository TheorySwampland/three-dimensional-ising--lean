module

public import UniqueCFT.Model.Report.Profile.SlotTable

/-! A physical many-point kernel with an unrestricted level at one
chosen insertion and scalar insertions everywhere else. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel level)
open Rigidity.Arc (inducedGroup inducedSpace inducedComplete)
open Rigidity.Profile
open _root_.UniqueCFT.Report.Profile.Frame (coord transfer input)
open scoped Classical TensorProduct

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    {hμ : IsSubsequentialScalingLimit ν p mesh μ}
    {hcf : IsConformalField μ Δ} {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {ι : Type*}

local notation "W" => A ⊗[ℝ] (scalarLevel hμ hcf)

local instance (priority := low) freeGroup : NormedAddCommGroup A := inducedGroup A
local instance (priority := low) freeSpace : NormedSpace ℝ A := inducedSpace A

variable [DecidableEq ι]

def slotLevel (i : ι) (e : ℝ) (j : ι) : ℝ := if j = i then e else 3

theorem slotLevel_self (i : ι) (e : ℝ) : slotLevel i e i = e := ite_eq_left rfl

theorem slotLevel_other {i j : ι} (e : ℝ) (h : j ≠ i) : slotLevel i e j = 3 := ite_eq_right h

variable (A hμ hcf) in
def frameShift {d t : ℝ} (he : d = t) : Frame A hμ hcf d ≃L[ℝ] Frame A hμ hcf t :=
  he ▸ ContinuousLinearEquiv.refl ℝ (Frame A hμ hcf d)

variable (A hμ hcf) in
def slotCoord (i : ι) (e : ℝ) :
    (A ⊗[ℝ] ↥(level hcf.1 e)) ≃ₗ[ℝ] Frame A hμ hcf (slotLevel i e i) :=
  (coord A hμ hcf e).symm.trans
    (frameShift A hμ hcf (slotLevel_self i e).symm).toLinearEquiv

def slotArgs (i : ι) (e : ℝ) (v : ι → W) (j : ι) :
    Frame A hμ hcf (slotLevel i e j) :=
  if h : j = i then 0 else
    frameShift A hμ hcf (slotLevel_other e h).symm (scalarIn A hμ hcf (v j))

theorem slotArgs_update (i : ι) (e : ℝ) (v : ι → W) (y : W) :
    slotArgs i e (Function.update v i y) = slotArgs i e v := by
  funext j
  by_cases h : j = i
  · simp only [slotArgs,dite_eq_left h]
  simp only [slotArgs,dite_eq_right h,Function.update_of_ne h]

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)

omit [DecidableEq ι] in
theorem shifted_input {d t : ℝ} (he : d = t) (x : Frame A hμ hcf d) :
    input G t (frameShift A hμ hcf he x) = input G d x := by
  subst t
  rfl

theorem slotInput (i : ι) (e : ℝ) (x : A ⊗[ℝ] ↥(level hcf.1 e)) :
    input G (slotLevel i e i) (slotCoord A hμ hcf i e x) = (G.marker e).M x :=
  shifted_input G (slotLevel_self i e).symm ((coord A hμ hcf e).symm x)

variable [Fintype ι] (ℓ : Arc.Local A P.menu.A →ₗ[A] A)

def freeSlot (e : ℝ) (x : Config ι) (v : ι → W) (i : ι) : Frame A hμ hcf e →L[ℝ] A :=
  let d := slotLevel i e
  (Short.atSlot (slotArgs i e v) i (Rigidity.Profile.kernel
    (V := ContinuousMultilinearMap ℝ (fun j => Frame A hμ hcf (d j)) A)
    n (slotCoupling G d) (slotTable G ℓ d) x)).comp
      (frameShift A hμ hcf (slotLevel_self i e).symm).toContinuousLinearMap

def fixedSlot (x : Config ι) (v : ι → W) : A :=
  Rigidity.Profile.kernel (V := ContinuousMultilinearMap ℝ (fun _ : ι => Frame A hμ hcf 3) A)
    n (slotCoupling G (fun _ => 3)) (slotTable G ℓ (fun _ => 3)) x
      (fun j => scalarIn A hμ hcf (v j))

theorem freeSlot_update (e : ℝ) (x : Config ι) (v : ι → W) (i : ι) (y : W) :
    freeSlot G ℓ e x (Function.update v i y) i = freeSlot G ℓ e x v i := by
  unfold freeSlot
  rw [slotArgs_update]

end UniqueCFT.Report.Profile
end
