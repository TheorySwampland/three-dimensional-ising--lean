module

public import UniqueCFT.Conformal.Pressure.NotchTube
public import UniqueCFT.Conformal.Pressure.Notch
public import UniqueCFT.Conformal.Pressure.Turn
public import UniqueCFT.Conformal.Pressure.Line
public import UniqueCFT.Conformal.Pressure.Budget.Swap
public import UniqueCFT.Lattice.Planar.Notch.Outer
public import UniqueCFT.Lattice.Planar.Rejoin
public import UniqueCFT.Conformal.Strict.Result

/-! The physical disk identification supplies the planar data used in
the interval-lift argument. Even the auxiliary vacuum-preserving motion
is built from the observed reflection and the two null translations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Geometry.Wedge Geometry.Pulse Pulse PulseWord.Algebra
open UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Table
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {R h τ k : ℝ}

theorem switch_motion (C : CutData K.system) (V : RailMotion G.net G.vacuum R) (a : ℝ) :
    ∃ u : Motion H, u G.vacuum = G.vacuum ∧
    ∀ U, IsOpen U → conjugate u (G.net.alg U) =
      conjugate (translation C.translation (a,0,a)) (G.net.alg U) := by
  refine ⟨K.weyl.vertical a * Pressure.turn K V (-a),?_,?_⟩
  · simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, Pressure.turn_fixes,
      K.vacuum_vertical]
  intro U ho
  have hi : IsOpen ((fun p : Point => p + (a,0,0)) '' U) :=
    (Homeomorph.addRight (a,0,0)).isOpenMap _ ho
  rw [conjugate_mul,Pressure.turn_on_open C V _ ho,Pressure.railShift,neg_neg,
    translate_eq (N := G.net) C.covariant,translate_eq (N := G.net) C.covariant,
    K.vertical_image _ _ hi,image_image]
  apply congrArg G.net.alg
  have he (p : Point) : nullMove 0 0 a (p+(a,0,0)) = p+(a,0,a) := by
    obtain ⟨q,x,u⟩ := p
    simp [nullMove]
  simp only [he]

variable [TopologicalSpace.SeparableSpace H]
    {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)
    (he : e (Planar.vacuum globalGerm μ.toMeasure) = G.vacuum)
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      G.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    (C : CutData K.system) (hcost : IsolatedCost G.vacuum (planeNet G.net))

include hμ he hd C hcost

omit [TopologicalSpace.SeparableSpace H] in
theorem platform (hΩ : ‖G.vacuum‖ = 1) (V : RailMotion G.net G.vacuum R) :
    Capped.PlatformData C G.vacuum where
  vacuum := rfl
  unit := hΩ
  cyclic := G.cyclic
  planar := D.plane_local (ν := ν) hμ e hd
  circle := ⟨1,D.plane_cover (ν := ν) hμ e hd 1⟩
  rigid := D.plane_rigid (ν := ν) hμ e hd he
  horizontal := D.horizontal_removal (ν := ν) hμ e hd
  boosts := Short.boosts K
  propagate := D.propagates (ν := ν) hμ e hd C.covariant
  cost := hcost
  reflected := Pressure.MixedCut.reflected_cost (Pressure.MixedCut.of_cutData C hΩ) K hΩ
  outer := by
    change Notch.Outer (planeNet G.net)
    rw [D.represent_planeNet_eq (ν := ν) hμ e hd]
    exact D.notch_outer (ν := ν) hμ e
  reflection := ⟨Pressure.Budget.reflection K⟩
  translate := switch_motion C V

theorem tube_duality (d : RailSchedule G.net G.vacuum R) (v : Vacuum G.vacuum)
    (hr : (spatialGain G.vacuum).Represents G.vacuum)
    (s : Speed R h τ k) (V : RailMotion G.net G.vacuum R)
    (hf : ∀ w : PulseWord.Path, GoodTube (planeNet G.net) R (duration h w)) :
    TubeDuality G.net s :=
  (D.platform (ν := ν) hμ e he hd C hcost v.unit V).tube_of_split d v hr
    (D.annular_plane (ν := ν) hμ e hd) (D.plane_cover (ν := ν) hμ e hd R) s V hf

end UniqueCFT.Entropy.Planar.Records
end
