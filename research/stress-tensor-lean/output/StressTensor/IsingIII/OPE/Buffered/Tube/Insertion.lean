module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Rotation
public import StressTensor.IsingIII.RealTime.Candidate.Joint
public import StressTensor.IsingIII.FieldIdentity.Point.Limit
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic
import Mathlib.Tactic.Ring

/-! A single final field after a reflected reflectedPrefix. The placement of the
last point is arbitrary within the absolute forward tube, and no
conversion of tensor components enters this Hilbert space equality. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open QFTInfra.WightmanAxiom.JointField (TensorLabel)
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.RealTime.Candidate (place place_wick place_last labels observed Event)
open StressTensor.IsingIII.RealTime.Tube (timeAxis)
open UniqueCFT.Diamond.Domain (vertical)
open StressTensor.IsingIII.FieldIdentity (VacuumMap)

variable {R : WightmanFamily 2} {Label : Type*} {J : JointField 2 (GNS.space R) Label}
    {W : JointDistribution 2 Label} (hJ : J.IsRegular) (hW : J.Represents W)

/-- The one-point tube vector is the original vacuum map in the
three spacetime coordinates. -/
theorem point_single (l : Label) (z : Fin 3 → ℂ) :
    point (distribution hJ hW (fun _ : Fin 1 => l)) (fun _ => z) =
      (VacuumMap.ofJoint J hJ l).wave z := by
  let f := packet (fun _ : Fin 1 => z)
  have he : flattenCLEquiv 1 (2+1) (fun _ => z) = z := by
    ext i
    fin_cases i <;> rfl
  have ht (x : Config 2 1) : test 1 f x = ∏ i : Fin 1, physicsFourierFlatInvCLM f (x i) := by
    rw [Fin.prod_univ_one]
    change physicsFourierFlatInvCLM f (flattenCLEquivReal 1 (2+1) x) =
      physicsFourierFlatInvCLM f (x 0)
    apply congrArg (physicsFourierFlatInvCLM f)
    ext i
    fin_cases i <;> rfl
  change distribution hJ hW (fun _ : Fin 1 => l) (test 1 f) = _
  rw [distribution_word hJ hW _ (fun _ => physicsFourierFlatInvCLM f) _ ht]
  simp only [JointField.wordVector, JointField.vector, JointField.word, List.ofFn_succ,
    List.ofFn_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp only [f, packet, he]
  rfl

/-- Magnetic coordinates relative to the cut one unit before the origin. -/
def reflectedPrefix (Y : Config 2 n) : Config 2 n :=
  fun k => Wick.timeMirror.motion (Y k) - Radial.axis 0

theorem reflectedPrefix_ordered {Y : Config 2 n} (hm : StrictMono fun k => -(Y k 0))
    (hp : ∀ k, 1 < -(Y k 0)) : Magnetic.Ordered (reflectedPrefix Y) := by
  have he (k : Fin n) : reflectedPrefix Y k 0 = -(Y k 0) - 1 := by
    simp [reflectedPrefix, Wick.timeMirror_apply, QFTInfra.OsterwalderSchraderAxiom.timeReflection,
      Radial.axis]
  exact ⟨fun k => by rw [he]; exact sub_pos.mpr (hp k),
    fun k j hkj => by simp only [he]; exact sub_lt_sub_right (hm hkj) 1⟩

theorem place_splice (Y : Config 2 n) (a : Event) :
    splice (wickRotate (reflectedPrefix Y)) (fun _ : Fin 1 => timeAxis (vertical 1))
      (a - timeAxis (vertical 1)) = place (wickRotate (-Y)) a := by
  funext k
  cases k using Fin.lastCases with
  | last =>
    rw [place_last]
    funext i
    simp only [splice, Fin.append_right_eq_snoc, Fin.snoc_last, Pi.sub_apply,
      add_sub_cancel]
  | cast k =>
    rw [place_wick]
    funext i
    simp only [splice, Fin.append_right_eq_snoc, Fin.snoc_castSucc, Pi.sub_apply, Pi.add_apply]
    fin_cases i <;>
      simp [wickRotate, reflectedPrefix, Wick.timeMirror_apply,
        QFTInfra.OsterwalderSchraderAxiom.timeReflection, Radial.axis,
        timeAxis, RealTime.Tube.ray, RealTime.Tube.realPoint, Diamond.time, vertical] <;> ring

theorem final_labels {σ : Label} (hreal : J.adjoint σ = σ) (S : TensorLabel 2 Label)
    (n : ℕ) (i j : Fin 3) :
    pairLabels J (fun _ : Fin n => σ) (fun _ : Fin 1 => S i j) = labels σ S n i j := by
  simp only [pairLabels, hreal, Fin.append_right_eq_snoc, labels]

theorem single_mem :
    (fun _ : Fin 1 => timeAxis (vertical 1)) ∈ forwardTube 2 1 := by
  change ForwardDirection (fun _ : Fin 1 => RealTime.Tube.imagPart (timeAxis (vertical 1)))
  intro k
  fin_cases k
  simpa [RealTime.Tube.region] using RealTime.Tube.heat_region (show (0 : ℝ) < 1 from one_pos)

/-- A reflected magnetic prefix followed by a single damped field.
The right side can be any scalar branch with the given boundary data. -/
theorem last_point (hs : JointSpectralSupport W) {σ : Label} (hreal : J.adjoint σ = σ)
    {S : TensorLabel 2 Label} {F : RealTime.Candidate.Word (n+1)}
    (hB : ∀ i j, UniqueCFT.Tube.Boundary (F i j) (observed W σ S n i j))
    {Y : Config 2 n} (hm : StrictMono fun k => -(Y k 0)) (hp : ∀ k, 1 < -(Y k 0))
    {a : Event} (ha : place (wickRotate (-Y)) a ∈ forwardTube 2 (n+1)) (i j : Fin 3) :
    ⟪point (distribution hJ hW (fun _ : Fin n => σ)) (wickRotate (reflectedPrefix Y)),
      (VacuumMap.ofJoint J hJ (S i j)).damped 1⟫_ℂ = F i j (place (wickRotate (-Y)) a) := by
  have hY := reflectedPrefix_ordered hm hp
  have hz : wickRotate (reflectedPrefix Y) ∈ forwardTube 2 n :=
    IsingI.wickRotate_mem_forwardTube fun k => ⟨hY.1 k,fun _ h => hY.2 h⟩
  have hc := (place_splice Y a).symm ▸ ha
  have he := joint_point_inner hJ hW hs (fun _ : Fin n => σ) (fun _ : Fin 1 => S i j)
    hz single_mem (c := a - timeAxis (vertical 1)) hc
  rw [point_single, final_labels hreal, place_splice] at he
  exact he.trans (eq_of_boundary (joint_boundary hs _ (labels σ S n i j)) (hB i j) ha)

#check @point_single
#print axioms point_single
#check @place_splice
#print axioms place_splice
#check @last_point
#print axioms last_point

end StressTensor.IsingIII.OPE.Buffered.Tube
end
