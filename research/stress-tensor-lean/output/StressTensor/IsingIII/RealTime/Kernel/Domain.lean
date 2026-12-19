module

public import StressTensor.IsingIII.RealTime.Tube.Wick
public import UniqueCFT.Conformal.Spectrum.Ground

/-! Difference-only forward tubes for a finite ordered chain. No cone
condition is imposed on the first point. The inequalities on neighboring
increments have no instances for either an empty or a one-letter chain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Kernel

open UniqueCFT UniqueCFT.GNS.Spectrum Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open scoped InnerProductSpace Topology

variable {R : WightmanFamily 2} {n : ℕ} {z w : ComplexConfig 2 n} {ε δ : ℝ}

/-- Pure positive imaginary time, with the physical time normalization. -/
def delay (t : ℝ) := Tube.timeAxis (vertical t)

theorem delay_zero : delay 0 = 0 := by simp [delay, Tube.timeAxis, Tube.ray, vertical]

theorem delay_add (a b : ℝ) : delay (a+b) = delay a + delay b := by
  simp only [delay, Tube.timeAxis, Tube.ray, vertical, Complex.ofReal_add, add_mul, add_smul]

theorem delay_sub (a b : ℝ) : delay (a-b) = delay a - delay b := by
  simp only [delay, Tube.timeAxis, Tube.ray, vertical, Complex.ofReal_sub, sub_mul, sub_smul]

theorem delay_closed (he : 0 ≤ ε) : delay ε ∈ Tube.closed := Tube.heat_closed he

theorem delay_region (he : 0 < ε) : delay ε ∈ Tube.region := Tube.heat_region he

theorem delay_continuous : Continuous delay :=
  Tube.timeAxis_continuous.comp (Complex.continuous_ofReal.mul continuous_const)

/-- The displacement after a letter, including removal of both adjacent heat steps. -/
def step (ε : ℝ) (z : ComplexConfig 2 n) (i : Fin n) : Tube.PointC :=
  if hi : i.val+1 < n then z ⟨i.val+1,hi⟩ - z i - delay (2*ε) else 0

def ordered (n : ℕ) : Set (ComplexConfig 2 n) :=
  {z | ∀ (i : Fin n) (hi : i.val+1 < n), z ⟨i.val+1,hi⟩ - z i ∈ Tube.region}

def Fits (z : ComplexConfig 2 n) (ε : ℝ) : Prop :=
  ∀ (i : Fin n) (hi : i.val+1 < n), z ⟨i.val+1,hi⟩ - z i - delay (2*ε) ∈ Tube.closed

def Room (z : ComplexConfig 2 n) (ε : ℝ) : Prop :=
  ∀ (i : Fin n) (hi : i.val+1 < n), z ⟨i.val+1,hi⟩ - z i - delay (2*ε) ∈ Tube.region

theorem step_eq (ε : ℝ) (z : ComplexConfig 2 n) (i : Fin n) (hi : i.val+1 < n) :
    step ε z i = z ⟨i.val+1,hi⟩ - z i - delay (2*ε) := by rw [step, dite_eq_left hi]

theorem step_end (ε : ℝ) (z : ComplexConfig 2 n) (i : Fin n) (hi : ¬i.val+1 < n) :
    step ε z i = 0 := by rw [step, dite_eq_right hi]

theorem Fits.step_mem (hz : Fits z ε) (i : Fin n) : step ε z i ∈ Tube.closed := by
  unfold step
  split
  · exact hz i _
  exact Tube.closed_zero

theorem Fits.ordered (hz : Fits z ε) (he : 0 < ε) : z ∈ ordered n := by
  intro i hi
  have h := Tube.region_add (delay_region (mul_pos two_pos he)) (hz i hi)
  rwa [add_sub_cancel] at h

theorem Room.fits (hz : Room z ε) : Fits z ε :=
  fun i hi => Tube.region_closed (hz i hi)

theorem ordered_iff : z ∈ ordered n ↔ Room z 0 := by
  simp only [ordered, Room, Set.mem_ofPred_eq, mul_zero, delay_zero, sub_zero]

theorem ordered_of_forward (hz : z ∈ QFTInfra.Foundation.Tube.forwardTube 2 n) :
    z ∈ ordered n :=
  fun i _ => Tube.sub_region hz (show i < ⟨i.val+1,_⟩ from Nat.lt_succ_self _)

theorem room_nhds (hz : Room z ε) : ∀ᶠ w in 𝓝 z, Room w ε := by
  unfold Room
  refine eventually_all.mpr fun i => eventually_all.mpr fun hi => ?_
  have hc : Continuous (fun w : ComplexConfig 2 n => w ⟨i.val+1,hi⟩ - w i - delay (2*ε)) :=
    by fun_prop
  exact (hc.tendsto z).eventually (Tube.region_open.mem_nhds (hz i hi))

theorem ordered_open (n : ℕ) : IsOpen (ordered n) :=
  isOpen_iff_mem_nhds.mpr fun _ hz =>
    (room_nhds (ordered_iff.mp hz)).mono fun _ hw => ordered_iff.mpr hw

theorem room_small (hz : z ∈ ordered n) : ∀ᶠ ε in 𝓝 0, Room z ε := by
  unfold Room
  refine eventually_all.mpr fun i => eventually_all.mpr fun hi => ?_
  have hc : Continuous (fun ε => z ⟨i.val+1,hi⟩ - z i - delay (2*ε)) :=
    continuous_const.sub (delay_continuous.comp (continuous_const.mul continuous_id))
  exact (hc.tendsto 0).eventually (Tube.region_open.mem_nhds ((ordered_iff.mp hz) i hi))

theorem exists_room (hz : z ∈ ordered n) : ∃ ε : ℝ, 0 < ε ∧ Room z ε :=
  ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    ((room_small hz).filter_mono nhdsWithin_le_nhds)).exists

/-- Time component minus Euclidean spatial length of the imaginary displacement. -/
def clearance (u : Tube.PointC) : ℝ :=
  (u 0).im - Real.sqrt ((u 1).im ^ 2 + (u 2).im ^ 2)

theorem delay_iff (u : Tube.PointC) (t : ℝ) :
    u - delay t ∈ Tube.closed ↔ t ≤ clearance u := by
  have he : Tube.imagPart (u - delay t) = Tube.imagPart u - t • Diamond.time := by
    change Tube.imagPart u - Tube.imagPart (Tube.ray Diamond.time (vertical t)) = _
    rw [Tube.imagPart_ray, vertical_im]
  change Tube.imagPart _ ∈ closedFutureCone 2 ↔ _
  rw [he, clearance, le_sub_comm, Real.sqrt_le_iff]
  simp only [closedFutureCone, Set.mem_ofPred_eq, square_eq, Fin.sum_univ_two,
    Tube.imagPart, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  norm_num [Diamond.time]

theorem fits_iff : Fits z ε ↔
    ∀ (i : Fin n) (hi : i.val+1 < n), 2*ε ≤ clearance (z ⟨i.val+1,hi⟩ - z i) := by
  exact ⟨fun h i hi => (delay_iff (z ⟨i.val+1,hi⟩ - z i) (2*ε)).mp (h i hi),
    fun h i hi => (delay_iff (z ⟨i.val+1,hi⟩ - z i) (2*ε)).mpr (h i hi)⟩

end StressTensor.IsingIII.RealTime.Kernel
end
