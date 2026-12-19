module

public import StressTensor.IsingIII.RealTime.Band.Core
public import StressTensor.IsingIII.RealTime.Oscillation.Field.Derivative
public import StressTensor.IsingIII.StarCore.Motion.Lorentz
public import UniqueCFT.Conformal.Spectrum.Dilation

/-! Physical Lorentz transformations and dilations on the original
magnetic Hilbert space. A bound for each direction on the time-energy
bands controls the same graph order in both frames. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Motion

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Matrix
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff Topology

variable {R : WightmanFamily 2} {x : GNS.space R}

/-- Relabeling the Hermitian magnetic words, with the positive density
factor for real tests separated from the change of coordinates. -/
structure Action (R : WightmanFamily 2) where
  U : GNS.space R ≃ₗᵢ[ℂ] GNS.space R
  physical : Point 2 ≃L[ℝ] Point 2
  letter : RealTest ≃ RealTest
  amplitude : ℝ
  positive : 0 < amplitude
  letter_apply : ∀ f y, letter f y = amplitude * f (physical.symm y)
  vector : ∀ u : List RealTest, U (GNS.vector R u) = GNS.vector R (u.map letter)

namespace Action

variable (A : Action R)

theorem relabel : Edge.Relabel R A.U A.letter := A.vector

theorem vacuum : A.U (GNS.vacuum R) = GNS.vacuum R := A.vector []

def symm : Action R where
  U := A.U.symm
  physical := A.physical.symm
  letter := A.letter.symm
  amplitude := A.amplitude⁻¹
  positive := inv_pos.mpr A.positive
  letter_apply := by
    intro f y
    have he := A.letter_apply (A.letter.symm f) (A.physical y)
    rw [Equiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply] at he
    change _ = A.amplitude⁻¹ * f (A.physical y)
    rw [he, inv_mul_cancel_left₀ A.positive.ne']
  vector := A.relabel.symm

theorem letter_shift (a : Point 2) :
    A.letter ∘ GNS.shift a = GNS.shift (A.physical a) ∘ A.letter := by
  funext f
  apply SchwartzMap.ext
  intro y
  simp only [Function.comp_apply, A.letter_apply, GNS.shift_apply, map_sub,
    ContinuousLinearEquiv.symm_apply_apply]

theorem translation (a : Point 2) (x : GNS.space R) :
    A.U (GNS.translation R a x) = GNS.translation R (A.physical a) (A.U x) := by
  let V := A.U.toContinuousLinearEquiv.toContinuousLinearMap
  have he : V.comp (GNS.translation R a) = (GNS.translation R (A.physical a)).comp V := by
    apply GNS.Family.ext_on_vectors
    intro u
    change A.U (GNS.translation R a (GNS.vector R u)) =
      GNS.translation R (A.physical a) (A.U (GNS.vector R u))
    rw [GNS.translation_vector, A.vector, A.vector, GNS.translation_vector, List.map_map,
      List.map_map, A.letter_shift]
  exact DFunLike.congr_fun he x

theorem intertwine (t : ℝ) (x : GNS.space R) :
    A.U ((GNS.timeGroup R (A.physical.symm Diamond.time)).U t x) =
      (evolution R).U t (A.U x) := by
  rw [evolution, GNS.timeGroup_apply, GNS.timeGroup_apply, A.translation, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]

end Action

section Lorentz

variable (R : WightmanFamily 2) {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsProperOrthochronous L)

def lorentz : Action R where
  U := StarCore.LorentzMotion.unitary R hL
  physical := StarCore.LorentzMotion.physical hL
  letter := StarCore.LorentzMotion.letter hL
  amplitude := 1
  positive := one_pos
  letter_apply := by
    intro f y
    rw [one_mul]
    rfl
  vector := StarCore.LorentzMotion.relabel R hL

theorem lorentz_letter (f : RealTest) (y : Point 2) :
    (lorentz R hL).letter f y = f (metricAdjoint L *ᵥ y) := rfl

theorem lorentz_physical (y : Point 2) : (lorentz R hL).physical y = L *ᵥ y := rfl

theorem lorentz_translation (a : Point 2) (x : GNS.space R) :
    (lorentz R hL).U (GNS.translation R a x) =
      GNS.translation R (L *ᵥ a) ((lorentz R hL).U x) :=
  (lorentz R hL).translation a x

end Lorentz

section Dilation

variable {μ : FieldLaw} {Δ r : ℝ} (hR : IsWightmanReconstruction μ R)
    (hs : IsScaleCovariant μ Δ) (hr : 0 < r)

def dilation : Action R where
  U := Diamond.dilationUnitary hR hs r
  physical := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  letter := Edge.scaleLetter Δ (Real.log r)
  amplitude := r ^ (Δ - 3)
  positive := Real.rpow_pos_of_pos hr _
  letter_apply := by
    intro f y
    change Diamond.scaleTest Δ (Real.log r) f y = r ^ (Δ - 3) * f (r⁻¹ • y)
    rw [Diamond.scaleTest_apply, Real.exp_neg, Real.exp_log hr, Real.rpow_def_of_pos hr]
  vector := Diamond.scaleGroup_vector hR hs _

theorem dilation_unitary : (dilation hR hs hr).U = Diamond.dilationUnitary hR hs r := rfl

theorem dilation_letter (f : RealTest) (y : Point 2) :
    (dilation hR hs hr).letter f y = r ^ (Δ - 3) * f (r⁻¹ • y) :=
  (dilation hR hs hr).letter_apply f y

theorem dilation_physical (y : Point 2) : (dilation hR hs hr).physical y = r • y := rfl

include hr in
theorem dilation_translation (a : Point 2) (x : GNS.space R) :
    Diamond.dilationUnitary hR hs r (GNS.translation R a x) =
      GNS.translation R (r • a) (Diamond.dilationUnitary hR hs r x) :=
  (dilation hR hs hr).translation a x

end Dilation

/-! ## All directional powers on the time-smooth domain -/

theorem direction_contDiff (v : Point 2) (hx : Smooth R x) (k : ℕ) :
    ContDiff ℝ k (fun t => (GNS.timeGroup R v).U t x) := by
  induction k generalizing x with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using (GNS.timeGroup R v).continuous x
  | succ k ih =>
    have hm := PointMatrix.direction_mem v hx
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_energy_at (GNS.timeGroup R v) hm t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t => (GNS.timeGroup R v).U t x) =
      fun t => Complex.I • (GNS.timeGroup R v).U t (energy (GNS.timeGroup R v) x)
      from funext fun t => (hasDerivAt_energy_at (GNS.timeGroup R v) hm t).deriv]
    exact (ih (PointMatrix.direction_smooth v hx)).const_smul Complex.I

theorem smooth_direction (v : Point 2) (hx : Smooth R x) :
    SmoothVector (GNS.timeGroup R v) x :=
  contDiff_infty.mpr (direction_contDiff v hx)

namespace Action

variable (A : Action R)

theorem smooth (hx : Smooth R x) : Smooth R (A.U x) :=
  Band.transport_smooth A.intertwine (smooth_direction _ hx)

theorem smooth_iff : Smooth R (A.U x) ↔ Smooth R x := by
  refine ⟨fun h => ?_, A.smooth⟩
  have he : Smooth R (A.U.symm (A.U x)) := A.symm.smooth h
  rwa [LinearIsometryEquiv.symm_apply_apply] at he

end Action

theorem shift_smooth (v : Point 2) (hx : Smooth R x) :
    Smooth R (Band.shift (GNS.timeGroup R v) x) := by
  unfold Smooth SmoothVector Band.shift
  simp only [map_add]
  exact hx.add (PointMatrix.direction_smooth v hx)

theorem power_smooth (v : Point 2) (hx : Smooth R x) (k : ℕ) :
    Smooth R ((Band.shift (GNS.timeGroup R v))^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact shift_smooth v ih

/-- A single factor costs at most the bandwidth times the directional
speed, plus the identity term. -/
theorem shift_band (v : Point 2) (hx : Smooth R x) (m : ℕ) :
    ‖project R m (Band.shift (GNS.timeGroup R v) x)‖ ≤
      ((1 + speed v) * ((m : ℝ) + 1)) * ‖project R m x‖ := by
  have hT : ‖project R m (energy (evolution R) x)‖ ≤
      ((m : ℝ) + 1) * ‖project R m x‖ := by
    rw [project, Band.proj_energy hx.mem]
    exact Band.energy_upper (spectrum R) (Band.proj_mem _ m x)
  have hV := (PointMatrix.direction_bound v hx m).trans
    (mul_le_mul_of_nonneg_left hT (speed_nonneg v))
  rw [Band.shift, map_add, mul_assoc, add_mul, one_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (le_mul_of_one_le_left (norm_nonneg _) (by simp)) hV)

theorem power_band (v : Point 2) (hx : Smooth R x) (k m : ℕ) :
    ‖project R m ((Band.shift (GNS.timeGroup R v))^[k] x)‖ ≤
      ((1 + speed v) * ((m : ℝ) + 1))^k * ‖project R m x‖ := by
  have hv := speed_nonneg v
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (shift_band v (power_smooth v hx k) m).trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem power_bound (v : Point 2) (hx : Smooth R x) (k : ℕ) :
    ‖(Band.shift (GNS.timeGroup R v))^[k] x‖ ≤ (1 + speed v)^k * graphNorm k x := by
  have hv := speed_nonneg v
  have hp := Band.parseval (spectrum R) ((Band.shift (GNS.timeGroup R v))^[k] x)
  unfold graphNorm
  apply (sq_le_sq₀ (norm_nonneg ((Band.shift (GNS.timeGroup R v))^[k] x))
    (mul_nonneg (pow_nonneg (add_nonneg zero_le_one hv) k)
      (norm_nonneg ((Band.shift (evolution R))^[k] x)))).mp
  rw [mul_pow, ← hp.tsum_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Band.weight_le (spectrum R) hx k) (sq_nonneg _))
  rw [← tsum_mul_left]
  refine hp.summable.tsum_le_tsum (fun m => ?_) ((Band.weight_summable (spectrum R) hx k).mul_left _)
  rw [Band.weight, ← mul_pow, ← mul_assoc, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (power_band v hx k m) 2

namespace Action

variable (A : Action R)

/-- No increase of graph order occurs under a change of frame. -/
theorem graph_bound (hx : Smooth R x) (k : ℕ) :
    graphNorm k (A.U x) ≤ (1 + speed (A.physical.symm Diamond.time))^k * graphNorm k x := by
  rw [graphNorm, Band.transport_power A.intertwine (smooth_direction _ hx), A.U.norm_map]
  exact power_bound _ hx k

variable {ι : Type*} {l : Filter ι} {u : ι → GNS.space R}

theorem graph_tendsto (hx : Smooth R x) (hu : ∀ i, Smooth R (u i)) (k : ℕ)
    (ht : Tendsto (fun i => graphNorm k (u i - x)) l (𝓝 0)) :
    Tendsto (fun i => graphNorm k (A.U (u i) - A.U x)) l (𝓝 0) := by
  have hd (i : ι) : Smooth R (u i - x) := by
    unfold Smooth SmoothVector
    simp only [map_sub]
    exact (hu i).sub hx
  simp_rw [← map_sub]
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => A.graph_bound (hd i) k) ?_
  simpa only [mul_zero] using ht.const_mul ((1 + speed (A.physical.symm Diamond.time))^k)

theorem symm_graph_tendsto (hx : Smooth R x) (hu : ∀ i, Smooth R (u i)) (k : ℕ)
    (ht : Tendsto (fun i => graphNorm k (u i - x)) l (𝓝 0)) :
    Tendsto (fun i => graphNorm k (A.U.symm (u i) - A.U.symm x)) l (𝓝 0) :=
  A.symm.graph_tendsto hx hu k ht

end Action

#check @Action
#print axioms Action
#check @Action.relabel
#print axioms Action.relabel
#check @Action.vacuum
#print axioms Action.vacuum
#check @Action.symm
#print axioms Action.symm
#check @Action.letter_shift
#print axioms Action.letter_shift
#check @Action.translation
#print axioms Action.translation
#check @Action.intertwine
#print axioms Action.intertwine
#check @lorentz
#print axioms lorentz
#check @lorentz_letter
#print axioms lorentz_letter
#check @lorentz_physical
#print axioms lorentz_physical
#check @lorentz_translation
#print axioms lorentz_translation
#check @dilation
#print axioms dilation
#check @dilation_unitary
#print axioms dilation_unitary
#check @dilation_letter
#print axioms dilation_letter
#check @dilation_physical
#print axioms dilation_physical
#check @dilation_translation
#print axioms dilation_translation
#check @direction_contDiff
#print axioms direction_contDiff
#check @smooth_direction
#print axioms smooth_direction
#check @Action.smooth
#print axioms Action.smooth
#check @Action.smooth_iff
#print axioms Action.smooth_iff
#check @shift_smooth
#print axioms shift_smooth
#check @power_smooth
#print axioms power_smooth
#check @shift_band
#print axioms shift_band
#check @power_band
#print axioms power_band
#check @power_bound
#print axioms power_bound
#check @Action.graph_bound
#print axioms Action.graph_bound
#check @Action.graph_tendsto
#print axioms Action.graph_tendsto
#check @Action.symm_graph_tendsto
#print axioms Action.symm_graph_tendsto
#check @Action.U
#print axioms Action.U
#check @Action.physical
#print axioms Action.physical
#check @Action.letter
#print axioms Action.letter
#check @Action.amplitude
#print axioms Action.amplitude
#check @Action.positive
#print axioms Action.positive
#check @Action.letter_apply
#print axioms Action.letter_apply
#check @Action.vector
#print axioms Action.vector

end StressTensor.IsingIII.RealTime.Motion
end
