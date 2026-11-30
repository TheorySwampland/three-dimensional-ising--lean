module

public import NonzeroQFT.SelectionContact
public import NonzeroQFT.SelectionGibbs
public import NonzeroQFT.Magnetization

/-! Compact-box bounds on the two-point measure near a coincidence diagonal. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The contribution of an ordered pair of sites to the probe-normalized second moment. -/
def contactKernel (ν : CriticalState) (N : ℕ) (x y : Site) : ℝ :=
  ((normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3)^2 * spinCorrelation ν (y - x)

theorem contactKernel_nonneg (ν : CriticalState) (N : ℕ) (x y : Site) :
    0 ≤ contactKernel ν N x y := mul_nonneg (sq_nonneg _) (ν.spinCorrelation_nonneg _)

/-- An integer cube of fixed physical size has at most a constant times N³ sites. -/
theorem card_box_mul_le (R N : ℕ) (hN : 0 < N) :
    ((box (R * N)).card : ℝ) ≤ (2*(R : ℝ)+1)^3 * (N : ℝ)^3 := by
  have hi (k : ℕ) : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2*k+1 := by
    rw [Int.card_Icc]; omega
  have hc (k : ℕ) : (box k).card = (2*k+1)^3 := by simp [box, hi]
  rw [hc, ← mul_pow]
  push_cast
  gcongr
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- A restricted row is bounded by the susceptibility of any cube containing
all the allowed displacements. -/
private theorem contactKernel_row_le (ν : CriticalState) (N m : ℕ) (x : Site)
    (S : Finset Site) (hm : ∀ y ∈ S, y - x ∈ box m) :
    ∑ y ∈ S, contactKernel ν N x y ≤
      ((normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3)^2 * boxSusceptibility ν m := by
  classical
  simp only [contactKernel, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [boxSusceptibility, ← Finset.sum_image (f := spinCorrelation ν) (g := fun y => y - x)
    (s := S) (by intro i _ j _ h; simpa using h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (by intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact hm y hy)
    (fun z _ _ => ν.spinCorrelation_nonneg z)

private theorem contactKernel_susceptibility_bound {ν : CriticalState} {N m : ℕ} (hN : 0 < N)
    {C : ℝ} (h : ((N : ℝ)⁻¹)^3 * boxSusceptibility ν m ≤
      C * (normalization ν selectionProbe (N : ℝ)⁻¹)^2) :
    ((normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3)^2 *
      boxSusceptibility ν m ≤ C / (N : ℝ)^3 := by
  let a := (N : ℝ)⁻¹
  let Z := normalization ν selectionProbe a
  have ha : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hz : 0 < Z := (ν.selectionProbe_variance N hN (isMagnetizationAtMesh ha)).1
  calc
    _ = (a^3 / Z^2) * (a^3 * boxSusceptibility ν m) := by dsimp [Z, a]; ring
    _ ≤ (a^3 / Z^2) * (C * Z^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by dsimp [a]; field_simp [hz.ne', (Nat.cast_pos.mpr hN : 0 < (N : ℝ)).ne']

/-- Uniform row and total masses on a compact box, and a vanishing near-diagonal
mass along radii setting an inner susceptibility record. -/
theorem CriticalState.exists_contactKernel_bounds (ν : CriticalState) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      (∀ x ∈ box (R*N), (∑ y ∈ box (R*N), contactKernel ν N x y) ≤ C / (N : ℝ)^3) ∧
      (∑ x ∈ box (R*N), ∑ y ∈ box (R*N), contactKernel ν N x y) ≤ C ∧
      ∀ m : ℕ, m ≤ N →
        (∀ k : ℕ, 0 < k → k ≤ N → boxSusceptibility ν k / boxSusceptibility ν N ≤ (k : ℝ)/N) →
        (∑ x ∈ box (R*N), ∑ y ∈ (box (R*N)).filter (fun y => y-x ∈ box m), contactKernel ν N x y)
          ≤ C * (((m : ℝ)+1)/N) := by
  obtain ⟨B, hB, hlarge⟩ := ν.exists_susceptibility_le_normalization_sq (2*R)
  obtain ⟨D, hD, hsmall⟩ := ν.exists_susceptibility_le_normalization_sq 1
  let A := (2*(R : ℝ)+1)^3
  let C := max B (max (A*B) (A*D))
  have h₁ : B ≤ C := le_max_left ..
  have h₂ : A*B ≤ C := (le_max_left ..).trans (le_max_right ..)
  have h₃ : A*D ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C, hB.trans_le h₁, ?_⟩
  intro N hN
  let n : ℝ := N
  have hn : 0 < n := Nat.cast_pos.mpr hN
  have hcard : ((box (R*N)).card : ℝ) ≤ A*n^3 := card_box_mul_le R N hN
  have hrow (x : Site) (hx : x ∈ box (R*N)) :
      ∑ y ∈ box (R*N), contactKernel ν N x y ≤ B/n^3 := by
    refine (contactKernel_row_le ν N (2*R*N) x _ ?_).trans
      (contactKernel_susceptibility_bound hN (hlarge N hN))
    intro y hy
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx hy ⊢
    intro i
    have hxi := hx i
    have hyi := hy i
    simp only [Pi.sub_apply, Nat.cast_mul, Nat.cast_ofNat] at *
    constructor <;> linarith
  refine ⟨fun x hx => (hrow x hx).trans (by gcongr), ?_, ?_⟩
  · calc
      _ ≤ ∑ _x ∈ box (R*N), B/n^3 := Finset.sum_le_sum hrow
      _ = ((box (R*N)).card : ℝ) * (B/n^3) := by simp
      _ ≤ (A*n^3)*(B/n^3) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A*B := by field_simp
      _ ≤ _ := h₂
  · intro m hm hrecord
    let k := max m 1
    have hkn : k ≤ N := max_le hm hN
    have hkpos : 0 < k := Nat.zero_lt_one.trans_le (le_max_right ..)
    have hk : (k : ℝ) ≤ (m : ℝ)+1 := by exact_mod_cast (show k ≤ m+1 by dsimp [k]; omega)
    have hχpos : 0 < boxSusceptibility ν N := by
      apply lt_of_lt_of_le (show 0 < spinCorrelation ν 0 by simp)
      apply Finset.single_le_sum (fun x _ => ν.spinCorrelation_nonneg x)
      simp [box, Fintype.mem_piFinset]
    have hrec := (div_le_iff₀ hχpos).mp (hrecord k hkpos hkn)
    have hlocal : ∀ x ∈ box (R*N),
        (∑ y ∈ (box (R*N)).filter (fun y => y-x ∈ box m), contactKernel ν N x y)
        ≤ (D/n^3)*(k/n) := by
      intro x _
      have hsub : box m ⊆ box k := by
        intro z hz
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
        intro i
        have hmk : (m:ℤ) ≤ k := by exact_mod_cast le_max_left m 1
        exact ⟨(neg_le_neg hmk).trans (hz i).1, (hz i).2.trans hmk⟩
      refine (contactKernel_row_le ν N k x _ (fun y hy => hsub (Finset.mem_filter.mp hy).2)).trans ?_
      let c := ((normalization ν selectionProbe n⁻¹)⁻¹ * (n⁻¹)^3)^2
      have hmass : c * boxSusceptibility ν N ≤ D/n^3 :=
        contactKernel_susceptibility_bound hN (by simpa using hsmall N hN)
      calc
        _ ≤ c * ((k/n) * boxSusceptibility ν N) := mul_le_mul_of_nonneg_left hrec (sq_nonneg _)
        _ = (c * boxSusceptibility ν N) * (k/n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hmass (by positivity)
    calc
      _ ≤ ∑ _x ∈ box (R*N), (D/n^3)*(k/n) := Finset.sum_le_sum hlocal
      _ = ((box (R*N)).card : ℝ) * ((D/n^3)*(k/n)) := by simp
      _ ≤ (A*n^3) * ((D/n^3)*(k/n)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (A*D)*(k/n) := by field_simp
      _ ≤ _ := mul_le_mul h₃ (div_le_div_of_nonneg_right hk hn.le) (by positivity) (hB.le.trans h₁)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
