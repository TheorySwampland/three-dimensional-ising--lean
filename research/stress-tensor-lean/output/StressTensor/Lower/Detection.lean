module

public import StressTensor.Lower.Vector
public import StressTensor.Lower.Linear
public import StressTensor.Lower.Frame
public import StressTensor.Shear.Direction
import UniqueCFT.Analysis.HarmonicProfile

/-! Detecting an exterior shear from the Ward response, before any
identification of the stress-spin-spin kernel or of its coefficient. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open MeasureTheory QFTInfra.Foundation UniqueCFT.Coupling UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {μ : FieldLaw} {Δ R : ℝ} {f g : RealTest} {v : Fin 3 → RealTest}
    {B : Insertion μ} {w : ℝ → Ambient μ}

def pairing (X : Ambient μ) (f g : RealTest) : ℝ :=
  ∫ ω, X ω * (ω f * ω g) ∂μ.toMeasure

/-- Rigid motion taking the origin to a point in the strain annulus. -/
def motion (x : Point 2) (i : Fin 5) : Rigid := ⟨frame i, frame_orthogonal i, x⟩

/-- Only the separated translation response of two probes is used. The
cube of radius R/2 around each strain point fits inside the radius-R ball. -/
def Reads (B : Insertion μ) : Prop :=
  ∀ {R : ℝ} {f g : RealTest} {v : Fin 3 → RealTest}, Pair R f g → Velocity R v →
    Ward.response μ 0 v ![f,g] = ∫ x, pairing (B x (R / 2) (strain v x)) f g

/-- Covariance for a single shear, tested outside the measurement ball.
No size, nonzero pairing or dilation law is assumed of these readings. -/
def ShearOrbit (B : Insertion μ) (w : ℝ → Ambient μ) : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ (U : Rigid) (f g : RealTest),
    HasCompactSupport (f : Point 2 → ℝ) → HasCompactSupport (g : Point 2 → ℝ) →
    tsupport (f : Point 2 → ℝ) ⊆ outsideAt U.shift R →
    tsupport (g : Point 2 → ℝ) ⊆ outsideAt U.shift R →
    pairing (B U.shift (R / 2) (transform U.Q cross)) f g =
      pairing (w R) (U.pull f) (U.pull g)

theorem Pair.exterior_at (h : Pair R f g) (hv : Velocity R v) {x : Point 2}
    (hx : x ∈ tsupport (strain v)) (i : Fin 2) :
    tsupport (![f,g] i : Point 2 → ℝ) ⊆ outsideAt x R := by
  intro y hy
  have he := (h.separated hv hx i y hy).trans_le (UniqueCFT.norm_le_euclidean_radius _)
  exact lt_trans (by linarith only [h.positive] : R < 2 * R) he

theorem pairing_expansion (hm : Magnetic μ Δ) (hl : Linear B)
    (ho : ShearOrbit B w) (h : Pair R f g) (hv : Velocity R v)
    {x : Point 2} (hx : x ∈ tsupport (strain v)) :
    pairing (B x (R / 2) (strain v x)) f g =
      ∑ i, (component (strain v x) i * 2) *
        pairing (w R) ((motion x i).pull f) ((motion x i).pull g) := by
  obtain ⟨T, hT⟩ := hl x (R / 2) (half_pos h.positive)
  have hA := expansion (strain v x) (Ward.strain_symm _ _) (hv.traceless _)
  have he (A : Tensor) : pairing (B x (R / 2) A) f g = ⟪T A, hm.vector f g⟫ := by
    rw [hT, hm.vector_pair]
    rfl
  rw [he, hA, map_sum, sum_inner, ← hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, real_inner_smul_left, ← he]
  exact congrArg ((component (strain v x) i * 2) * ·)
    (ho R h.positive (motion x i) f g h.left.compact h.right.compact
      (h.exterior_at hv hx 0) (h.exterior_at hv hx 1))

theorem pairing_vanishes (hl : Linear B) (hR : 0 < R) {x : Point 2}
    (hx : x ∉ tsupport (strain v)) :
    pairing (B x (R / 2) (strain v x)) f g = 0 := by
  obtain ⟨T, hT⟩ := hl x (R / 2) (half_pos hR)
  rw [image_eq_zero_of_notMem_tsupport hx, hT, map_zero, pairing]
  exact integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 μ.toMeasure).mono
    fun _ hh => mul_eq_zero_of_left hh _)

/-- Every admissible rigid pair leads to at least one exterior product
with nonzero pairing against the single off-diagonal component. -/
theorem detect_at (hm : Magnetic μ Δ) (hl : Linear B) (ho : ShearOrbit B w)
    (hr : Reads B) (h : Pair R f g) (hv : Velocity R v) :
    ∃ (x : Point 2) (i : Fin 5), x ∈ tsupport (strain v) ∧
      Exterior (2 * R) ((motion x i).pull f) ((motion x i).pull g) ∧
      pairing (w R) ((motion x i).pull f) ((motion x i).pull g) ≠ 0 := by
  have he := (hm.response_pos h hv 0).ne'
  rw [hr h hv] at he
  obtain ⟨x, hx⟩ := exists_ne_zero_of_integral_ne_zero he
  have hx' : x ∈ tsupport (strain v) :=
    by_contra fun hn => hx (pairing_vanishes hl h.positive hn)
  rw [pairing_expansion hm hl ho h hv hx'] at hx
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact ⟨x, i, hx', h.pulled hv (motion x i) hx', right_ne_zero_of_mul hi⟩

theorem detect_pair (hm : Magnetic μ Δ) (hl : Linear B) (ho : ShearOrbit B w)
    (hr : Reads B) (hR : 0 < R) :
    ∃ f g : RealTest, Exterior (2 * R) f g ∧
      (∫ φ, w R φ * (φ f * φ g) ∂μ.toMeasure) ≠ 0 := by
  obtain ⟨a, b, hab, _⟩ := exists_pair hR
  obtain ⟨u, hu⟩ := exists_velocity hR
  obtain ⟨x,i,_,he,hx⟩ := detect_at hm hl ho hr hab hu
  exact ⟨_, _, he, hx⟩

theorem detected (hm : Magnetic μ Δ) (hl : Linear B) (ho : ShearOrbit B w)
    (hr : Reads B) : Shear.Detected w := by
  obtain ⟨f,g,he,hx⟩ := detect_pair hm hl ho hr one_pos
  have hs : outside (2 * 1) ⊆ outside 1 :=
    fun _ h => lt_trans (by norm_num : (1 : ℝ) < 2 * 1) h
  refine ⟨1, one_pos, hm.vector f g,
    hm.vector_local he.compact_f he.compact_g (he.outside_f.trans hs) (he.outside_g.trans hs), ?_⟩
  rw [hm.vector_pair]
  exact hx

end StressTensor.Lower
end
