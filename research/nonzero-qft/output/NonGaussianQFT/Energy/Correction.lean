module

public import NonGaussianQFT.Energy.InverseReflection
public import NonGaussianQFT.Deletion.Dual
public import NonGaussianQFT.Grid.AttachVariance

/-! A potential corrected to vanish on the attached set can be tested in the
deleted domain. Averaging the deletion bound and passing to the limit controls
the reflected inverse covariance by the expected energy of the correction. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.HasEnergyBound

open Filter

variable {ν : CriticalState} (h : HasEnergyBound ν)
include h

/-- Weighted triangle estimate, multiplied through by the weight. -/
private theorem correction_energy (τ : ℝ) (v u : Profile) :
    τ * energy ν u ≤ τ * (1 + τ) * energy ν v + (1 + τ) * energy ν (v - u) := by
  have hp := energy_nonneg ν (τ • v + (v - u))
  rw [h.energy_add, h.energy_smul, h.cross_smul_left] at hp
  have he := h.energy_sub v (v - u)
  rw [sub_sub_cancel] at he
  linarith only [hp, congrArg (τ * ·) he]

/-- Test the odd error against a scaled odd trial. Its pairing is twice
the open-side pairing, and its energy costs at most four times as much. -/
private theorem correction_pair (i : Fin 3) (τ : ℝ) (w e : Profile)
    (hw : ∀ x ∈ w.support, 0 < x i) (he : ∀ x ∈ e.support, 0 < x i) :
    2 * τ * dot w e ≤
      τ ^ 2 * cov ν (w - mirror i w) (w - mirror i w) + energy ν e := by
  have hi := h.le_energy_sub_mirror i ((2 * τ) • w) e
    (fun x hx => hw x (Finsupp.support_smul hx)) he
  rw [map_smul (mirror i), ← smul_sub] at hi
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hi
  have hp := h.parallelogram e (mirror i e)
  rw [energy_mirror] at hp
  linarith only [hi, hp, energy_nonneg ν (e + mirror i e)]

private theorem correction_deleted (i : Fin 3) {τ : ℝ} (hτ : 0 < τ) (ht : τ ≤ 1)
    (w v u : Profile) (hw : ∀ x ∈ w.support, 0 < x i) (hv : ∀ x ∈ v.support, 0 < x i)
    (D : Finset Site) (hD : ∀ x ∈ D, 0 < x i) (hu : u.support ⊆ D) :
    τ * (2 * dot w v - (1 + τ) * energy ν v - τ * cov ν (w - mirror i w) (w - mirror i w)) ≤
      τ * (∑ x ∈ D, ∑ y ∈ D, w x * w y * Grid.G D x y) + 3 * energy ν (v - u) := by
  have he (x : Site) (hx : x ∈ (v - u).support) : 0 < x i := by
    rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hx | hx
    · exact hv x hx
    · exact hD x (hu hx)
  have hp := h.correction_pair i τ w (v - u) hw he
  rw [map_sub] at hp
  linarith only [hp, h.correction_energy τ v u,
    mul_le_mul_of_nonneg_left (h.le_deleted_variance D w u hu) hτ.le,
    mul_le_mul_of_nonneg_right ht (energy_nonneg ν (v - u))]

/-- Average before taking the box limit. Only the mean error enters. -/
private theorem correction_attached (n : ℕ) (i : Fin 3) {τ : ℝ} (hτ : 0 < τ) (ht : τ ≤ 1)
    (w v : Profile) (hw : ∀ x ∈ w.support, 0 < x i) (hv : ∀ x ∈ v.support, 0 < x i)
    (u : Finset Site → Profile)
    (hs : ∀ A, (u A).support ⊆ (box n).filter (fun x => 0 < x i) \ A)
    {ε : ℝ} (herr : Grid.attached n i (fun A => energy ν (v - u A)) ≤ ε) :
    τ * (2 * dot w v - (1 + τ) * energy ν v - τ * cov ν (w - mirror i w) (w - mirror i w)) ≤
      τ * attachedVariance n i w + 3 * ε := by
  let D := fun A : Finset Site => (box n).filter (fun x => 0 < x i) \ A
  have hd (A : Finset Site) (x : Site) (hx : x ∈ D A) : 0 < x i :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  have ha := Grid.attached_mono (r := n) (i := i) fun A =>
    h.correction_deleted i hτ ht w v (u A) hw hv (D A) (hd A) (hs A)
  rw [Grid.attached_const, Grid.attached_add, Grid.attached_const_mul,
    Grid.attached_const_mul] at ha
  exact ha.trans (add_le_add_right (mul_le_mul_of_nonneg_left herr (by norm_num)) _)

private theorem correction_trial (i : Fin 3) (v : Profile) (hv : ∀ x ∈ v.support, 0 < x i)
    (u : ℕ → Finset Site → Profile)
    (hs : ∀ᶠ n in atTop, ∀ A, (u n A).support ⊆ (box n).filter (fun x => 0 < x i) \ A)
    {ε τ : ℝ} (hτ : 0 < τ) (ht : τ ≤ 1)
    (herr : ∀ᶠ n in atTop, Grid.attached n i (fun A => energy ν (v - u n A)) ≤ ε)
    (w : Profile) (hw : ∀ x ∈ w.support, 0 < x i) :
    4 * dot w v - (1 + 2 * τ) * cov ν (w - mirror i w) (w - mirror i w) ≤
      2 * (1 + τ) * energy ν v + 6 * ε / τ := by
  have hlim :
      τ * (2 * dot w v - (1 + τ) * energy ν v - τ * cov ν (w - mirror i w) (w - mirror i w)) ≤
        τ * (cov ν w w - cov ν w (mirror i w)) + 3 * ε := by
    apply ge_of_tendsto (((tendsto_attached_variance ν i w hw).const_mul τ).add_const (3 * ε))
    filter_upwards [hs, herr] with n hn he
    exact h.correction_attached n i hτ ht w v hw hv (u n) hn he
  have hodd : cov ν (w - mirror i w) (w - mirror i w) =
      2 * (cov ν w w - cov ν w (mirror i w)) := by
    simp only [map_sub, LinearMap.sub_apply, cov_mirror, cov_symm ν (mirror i w) w]
    ring
  rw [← sub_le_iff_le_add', le_div_iff₀ hτ]
  linarith only [hlim, congrArg (τ * ·) hodd]

/-- Rescale the open-side trials to remove a common coefficient from
their covariance penalty. -/
private theorem odd_energy_of_scaled_trial (i : Fin 3) (v : Profile)
    (hv : ∀ x ∈ v.support, 0 < x i) {a B : ℝ} (ha : 0 < a)
    (ht : ∀ w : Profile, (∀ x ∈ w.support, 0 < x i) →
      4 * dot w v - a * cov ν (w - mirror i w) (w - mirror i w) ≤ B) :
    energy ν (v - mirror i v) ≤ a * B := by
  apply h.energy_sub_mirror_le i v hv
  intro w hw
  have hh := ht (a⁻¹ • w) (fun x hx => hw x (Finsupp.support_smul hx))
  rw [map_smul (mirror i), ← smul_sub] at hh
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh ha.le)
  apply le_of_eq
  field_simp

/-- A correction supported on the surviving sites with small expected error
forces the reflected inverse covariance of the original potential to be small. -/
theorem cross_le_of_correction (i : Fin 3) (v : Profile) (hv : ∀ x ∈ v.support, 0 < x i)
    (u : ℕ → Finset Site → Profile)
    (hs : ∀ᶠ n in atTop, ∀ A, (u n A).support ⊆ (box n).filter (fun x => 0 < x i) \ A)
    {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 < τ) (ht : τ ≤ 1)
    (herr : ∀ᶠ n in atTop, Grid.attached n i (fun A => energy ν (v - u n A)) ≤ ε) :
    |cross ν v (mirror i v)| ≤ 10 * τ * energy ν v + 10 * ε / τ := by
  have he := h.odd_energy_of_scaled_trial i v hv (show 0 < 1 + 2 * τ by positivity)
    (h.correction_trial i v hv u hs hτ ht herr)
  rw [h.energy_sub, energy_mirror, mul_div_assoc] at he
  rw [abs_of_nonpos (h.cross_mirror_nonpos i v hv), mul_div_assoc]
  have hvτ := mul_nonneg hτ.le (energy_nonneg ν v)
  have hετ := div_nonneg hε hτ.le
  linarith only [he, hvτ, mul_le_mul_of_nonneg_right ht hvτ, hετ,
    mul_le_mul_of_nonneg_right ht hετ]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.HasEnergyBound
end
