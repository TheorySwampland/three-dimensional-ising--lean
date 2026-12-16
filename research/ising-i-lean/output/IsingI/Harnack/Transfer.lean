module

public import IsingI.Harnack.Average
public import IsingI.Harnack.Sphere
import IsingI.Barrier.Response

/-! Transfer the height of a local peak to a point of a distant window.
Exactly one compensating charge is used in the first-moment lower bound
and in the second-moment upper bound. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

/-- Completing the square only uses the total charge and the lower
bound on the energy. The linear response simultaneously pays for the
charge energy and for the height squared. -/
private theorem absorb {c q t M P E H : ℝ} (hc : 0 < c) (hq : 0 < q)
    (ht : 2 * 27^2 * q * t = c * M) (he : c * q * H^2 ≤ E)
    (h : 2 * t * M + E ≤ 2 * P + 2 * t * (H * (27 * q))) :
    c * M^2 ≤ 4 * 27^2 * q * P ∧ E ≤ 4 * P := by
  have hsq : 4 * t * (H * (27*q)) ≤ E + 2 * t * M := by
    apply (mul_le_mul_iff_right₀ hc).mp
    linarith only [mul_le_mul_of_nonneg_left he hc.le, congrArg (fun a => 2 * t * a) ht,
      mul_nonneg hq.le (sq_nonneg (c*H - 2*27*t))]
  have h' : 2 * t * M + E ≤ 4 * P := by linarith only [h, hsq]
  have hE : 0 ≤ E := le_trans (by positivity) he
  have hM : 0 ≤ t * M := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * 27^2 * q by positivity)).mp
    linarith only [congrArg (fun a => a * M) ht, mul_nonneg hc.le (sq_nonneg M)]
  constructor
  · have h'' : 2 * t * M ≤ 4 * P := by linarith only [h', hE]
    linarith only [mul_le_mul_of_nonneg_left h'' (show 0 ≤ 27^2 * q by positivity),
      congrArg (fun a => a * M) ht]
  · linarith only [h', hM]

variable {T : Finset Site} {y z u : Site} {s : ℕ} {c q p : ℝ}

/-- Choose the scale of the inner source before applying the quadratic
separator estimate. Both conclusions concern the same nonnegative weight. -/
private theorem charge (hy : y ∈ T) (hz : z ∈ T) (hyz : s < latticeRadius (y-z))
    (hc : 0 < c) (hq : 0 < q)
    (hl : ∀ i ∈ sphere T z s, ∀ j ∈ sphere T z s, c * q ≤ G T i j)
    (hu : ∀ i ∈ sphere T z s, G T z i ≤ 27 * q) :
    ∃ w : Site → ℝ, (∀ i ∈ sphere T z s, 0 ≤ w i) ∧
      c * G T y z ^ 2 ≤ 4 * 27^2 * q * (∑ i ∈ sphere T z s, w i * G T y i) ∧
      (∑ i ∈ sphere T z s, ∑ j ∈ sphere T z s, w i * w j * G T i j) ≤
        4 * (∑ i ∈ sphere T z s, w i * G T y i) := by
  let F := sphere T z s
  let t := c * G T y z / (2 * 27^2 * q)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hc.le (G_nonneg _ _ _)) (by positivity)
  have ht' : 2 * 27^2 * q * t = c * G T y z := by
    unfold t
    field_simp
  obtain ⟨w, hw, he⟩ := sphere_response Barrier.response hy hz hyz ht
  have hE : c * q * (∑ i ∈ F, w i)^2 ≤ ∑ i ∈ F, ∑ j ∈ F, w i * w j * G T i j := by
    rw [mul_comm, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hl i hi j hj) (mul_nonneg (hw i hi) (hw j hj))
  have hU : (∑ i ∈ F, w i * G T z i) ≤ (∑ i ∈ F, w i) * (27 * q) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hu i hi) (hw i hi)
  exact ⟨w, hw, absorb hc hq ht' hE
    (he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hU (by positivity))))⟩

/-- The two factors to be cancelled can be proved positive as soon
as the original height is positive. Otherwise the bound is immediate. -/
private theorem cancel {M X P : ℝ} (hc : 0 < c) (hp : 0 < p) (hq : 0 < q)
    (hX : 0 ≤ X) (hP : c * M^2 ≤ 4 * 27^2 * q * P)
    (h : (c*p*P)^2 ≤ 2 * X * (27*p) * (4*M * (4*P))) :
    c^3 * p * M ≤ 128 * 27^3 * q * X := by
  rcases le_or_gt M 0 with hM | hM
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hM).trans (by positivity)
  have hP' : 0 < P := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hP) (by positivity)
  have h' : c^2 * p * P ≤ 32 * 27 * M * X := by
    apply (mul_le_mul_iff_right₀ (mul_pos hp hP')).mp
    linarith only [h]
  apply (mul_le_mul_iff_right₀ hM).mp
  linarith only [mul_le_mul_of_nonneg_left hP (show 0 ≤ c^2 * p by positivity),
    mul_le_mul_of_nonneg_left h' (show 0 ≤ 4 * 27^2 * q by positivity)]

/-- Transfer from the peak at z to a distant point u. The local
correlation scale is q and the distant one is p. -/
theorem transfer (hy : y ∈ T) (hz : z ∈ T) (hu : u ∈ T) (hyz : s < latticeRadius (y-z))
    (hc : 0 < c) (hq : 0 < q) (hp : 0 < p)
    (hlocal : ∀ i ∈ sphere T z s, ∀ j ∈ sphere T z s, c * q ≤ G T i j)
    (hpeak : ∀ i ∈ sphere T z s, G T y i ≤ 4 * G T y z)
    (hnear : ∀ i ∈ sphere T z s, G T z i ≤ 27 * q)
    (hfar : ∀ i ∈ sphere T z s, c * p ≤ G T i u)
    (hfar' : ∀ i ∈ sphere T z s, G T i u ≤ 27 * p) :
    c^3 * p * G T y z ≤ 128 * 27^3 * q * G T y u := by
  obtain ⟨w, hw, hP, hE⟩ := charge hy hz hyz hc hq hlocal hnear
  let F := sphere T z s
  have hpeak' : (∑ i ∈ F, ∑ j ∈ F, w i * w j * G T y i * G T i j) ≤
      4 * G T y z * (∑ i ∈ F, ∑ j ∈ F, w i * w j * G T i j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    rw [mul_right_comm _ (G T y i) (G T i j), mul_comm (4 * G T y z)]
    exact mul_le_mul_of_nonneg_left (hpeak i hi)
      (mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (G_nonneg T i j))
  apply cancel hc hp hq (G_nonneg T y u) hP
  refine (weighted hy hu sphere_subset hw hc hp hfar hfar').trans ?_
  have h₁ := G_nonneg T y u
  have h₂ := G_nonneg T y z
  exact mul_le_mul_of_nonneg_left
    (hpeak'.trans (mul_le_mul_of_nonneg_left hE (by positivity))) (by positivity)

end IsingI.Harnack
end
