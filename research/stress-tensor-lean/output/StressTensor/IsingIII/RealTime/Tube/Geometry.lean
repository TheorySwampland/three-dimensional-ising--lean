module

public import UniqueCFT.Conformal.Diamond.Future
public import UniqueCFT.Conformal.Spectrum.Physical
public import UniqueCFT.Conformal.Spectrum.Tube

/-! Complex displacements in the two-spatial-dimensional forward tube.
Coordinates use the same time index and future cone as the GNS reconstruction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Tube

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

/-- A single complex displacement, equivalently one row of a complex configuration. -/
abbrev PointC := Fin 3 → ℂ

def realPart (z : PointC) : Point 2 := fun j => (z j).re
def imagPart (z : PointC) : Point 2 := fun j => (z j).im
def realPoint (a : Point 2) : PointC := fun j => (a j : ℂ)
def ray (a : Point 2) (u : ℂ) : PointC := u • realPoint a
def timeAxis (u : ℂ) : PointC := ray Diamond.time u
def closed : Set PointC := {z | imagPart z ∈ closedFutureCone 2}
def region : Set PointC := {z | imagPart z ∈ openFutureCone 2}

variable {z w : PointC} {a b : Point 2} {u : ℂ} {t : ℝ}

theorem realPart_add (z w : PointC) : realPart (z+w) = realPart z + realPart w := rfl
theorem imagPart_add (z w : PointC) : imagPart (z+w) = imagPart z + imagPart w := rfl

theorem realPart_real (a : Point 2) : realPart (realPoint a) = a := rfl
theorem imagPart_real (a : Point 2) : imagPart (realPoint a) = 0 := rfl

theorem realPart_ray (a : Point 2) (u : ℂ) : realPart (ray a u) = u.re • a := by
  ext j
  simp [realPart, ray, realPoint]

theorem imagPart_ray (a : Point 2) (u : ℂ) : imagPart (ray a u) = u.im • a := by
  ext j
  simp [imagPart, ray, realPoint]

theorem realPart_continuous : Continuous realPart :=
  continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)

theorem imagPart_continuous : Continuous imagPart :=
  continuous_pi fun j => Complex.continuous_im.comp (continuous_apply j)

theorem region_open : IsOpen region :=
  Diamond.Future.isOpen_cone.preimage imagPart_continuous

theorem region_closed (hz : z ∈ region) : z ∈ closed := ⟨hz.1.le, hz.2.le⟩

theorem future_zero : (0 : Point 2) ∈ closedFutureCone 2 := by
  simpa using time_scale_future (h := 0) le_rfl

theorem future_add (ha : a ∈ closedFutureCone 2) (hb : b ∈ closedFutureCone 2) :
    a+b ∈ closedFutureCone 2 := by
  have hp : ![b 0, -b 1, -b 2] ∈ closedFutureCone 2 := by
    refine ⟨hb.1, ?_⟩
    simpa [square_eq, Fin.sum_univ_two] using hb.2
  have h := future_pair ha hp
  simp [Fin.sum_univ_succ] at h
  refine ⟨add_nonneg ha.1 hb.1, ?_⟩
  have hs := ha.2
  have ht := hb.2
  simp [square_eq, Fin.sum_univ_two] at hs ht ⊢
  linarith only [hs, ht, h]

theorem closed_zero : (0 : PointC) ∈ closed := future_zero

theorem real_closed (a : Point 2) : realPoint a ∈ closed := future_zero

theorem closed_add (hz : z ∈ closed) (hw : w ∈ closed) : z+w ∈ closed :=
  future_add hz hw

theorem region_add (hz : z ∈ region) (hw : w ∈ closed) : z+w ∈ region :=
  Diamond.Future.add_closed hz hw

theorem ray_closed (ha : a ∈ closedFutureCone 2) (hu : 0 ≤ u.im) : ray a u ∈ closed := by
  change imagPart _ ∈ closedFutureCone 2
  rw [imagPart_ray]
  exact Diamond.Future.closed_smul ha hu

theorem time_closed (hu : 0 ≤ u.im) : timeAxis u ∈ closed := ray_closed time_future hu

theorem time_region (hu : 0 < u.im) : timeAxis u ∈ region := by
  change imagPart (ray Diamond.time u) ∈ openFutureCone 2
  rw [imagPart_ray]
  exact Diamond.Future.future_time hu

theorem heat_closed (ht : 0 ≤ t) : timeAxis (vertical t) ∈ closed :=
  time_closed (by simpa using ht)

theorem heat_region (ht : 0 < t) : timeAxis (vertical t) ∈ region :=
  time_region (by simpa using ht)

theorem timeAxis_continuous : Continuous timeAxis :=
  continuous_id.smul continuous_const

theorem margin (hz : z ∈ region) :
    ∃ t : ℝ, 0 < t ∧ z - timeAxis (vertical t) ∈ region := by
  have hc : Continuous (fun s : ℝ => z - timeAxis (vertical s)) :=
    continuous_const.sub (timeAxis_continuous.comp (Complex.continuous_ofReal.mul continuous_const))
  have hh : z - timeAxis (vertical 0) ∈ region := by simpa [vertical, timeAxis, ray] using hz
  have he := (hc.tendsto 0).eventually (region_open.mem_nhds hh)
  exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

end StressTensor.IsingIII.RealTime.Tube
end
