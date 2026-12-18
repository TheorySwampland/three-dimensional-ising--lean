module

public import StressTensor.Route.Axial
public import StressTensor.Route.Face
public import StressTensor.Route.Forecast
public import StressTensor.Route.Character
public import StressTensor.Mirror.Growth
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Transfer one geometric lower bound to the two actual radius-one
templates. Radius comparisons use the floor of the physical separation,
and no subsequence is selected in the change of template. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTModel.Ising3D
open StressTensor.Mirror (forecast Growth Inside)
open UniqueCFT.Mixing (SpinLocal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)

variable {ν : CriticalState} {t B α K : ℝ} {h N : ℕ}

/-- Integer displacement sampled on the whole real half-line. -/
def distance (t : ℝ) : ℕ := ⌊4*t⌋₊

theorem distance_lower (ht : 1 ≤ t) : 2 * (⌊t⌋₊ + 1) ≤ distance t := by
  have h₁ : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have h₂ : 4 * ⌊t⌋₊ ≤ distance t := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.floor_le (by linarith : 0 ≤ t)]
  omega

theorem inside_one (ht : 1 ≤ t) : Inside t (box 1) := by
  intro i hi
  exact (mem_box_iff_latticeRadius_le.mp hi).trans (Nat.le_floor (by simpa using ht))

theorem diagonal_square (ν : CriticalState) (ht : 1 ≤ t) (hn : 2 * (⌊t⌋₊ + 1) ≤ N) :
    axialPair ν 0 (N : ℤ) 0 0 ≤ ‖forecast ν Mirror.diagonal_local t‖ ^ 2 := by
  have hf : SpinLocal (box 1) (J 0 0) := Mirror.diagonal_local
  have he := forecast_square ν hf (inside_one ht) hn
  rw [shift_J] at he
  have ha : axis 0 = 0 := by simp [axis]
  rw [axialPair, ha]
  exact (le_abs_self _).trans he

theorem face_square (ν : CriticalState) (ht : 1 ≤ t) (hn : 2 * (⌊t⌋₊ + 1) ≤ N) :
    facePair ν 0 (N : ℤ) 0 0 ≤ ‖forecast ν Mirror.face_local t‖ ^ 2 := by
  have hf : SpinLocal (box 1) (Jface 0 0) := Mirror.face_local
  have he := forecast_square ν hf (inside_one ht) hn
  rw [shift_Jface] at he
  have ha : axis 0 = 0 := by simp [axis]
  rw [facePair, ha]
  exact (le_abs_self _).trans he

/-- Both squared-norm transfers hold with one constant for every h and ν. -/
theorem forecast_lower :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (ν : CriticalState) (h : ℕ), 0 < h →
    ∀ (t : ℝ), 1 ≤ t → ∀ (N : ℕ), 2 * (⌊t⌋₊ + 1) ≤ N →
      c ^ (2 * h) * axialPair ν 0 N h h ≤ ‖forecast ν Mirror.diagonal_local t‖ ^ 2 ∧
      c ^ (2 * h) * facePair ν 0 N h h ≤ ‖forecast ν Mirror.face_local t‖ ^ 2 := by
  obtain ⟨u,hu,hu',h₁⟩ := diagonal_comparison
  obtain ⟨v,hv,_,h₂⟩ := face_comparison
  refine ⟨min u v, lt_min hu hv, lt_of_le_of_lt (min_le_left _ _) hu', ?_⟩
  intro ν h hp t ht N hn
  have hne : (0 : ℤ) ≠ (N : ℤ) := by omega
  have hd := (h₁ ν 0 N hne h 0 hp zero_le_one).2
  have hf := h₂ ν 0 N hne h hp
  constructor
  · refine le_trans ?_ (hd.lower.trans (diagonal_square ν ht hn))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_min hu.le hv.le) (min_le_left _ _) _) hd.left
  refine le_trans ?_ (hf.2.trans (face_square ν ht hn))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_min hu.le hv.le) (min_le_right _ _) _)
    (hf.1 h).1

private theorem growth_of_pair {a b P : ℝ → ℝ} {c : ℝ}
    (hB : 1 < B) (ha : 0 < α) (hg : Growth a B α)
    (hk : 0 < K) (hc : 0 < c)
    (hp : ∀ᶠ t : ℝ in atTop, K * a (4*t) ^ 2 ≤ P t)
    (hq : ∀ t : ℝ, 1 ≤ t → c * P t ≤ b t ^ 2) (hn : ∀ t, 0 ≤ b t) :
    Growth b B α := by
  apply hg.compare hB ha (by norm_num : (0 : ℝ) < 4)
    (Real.sqrt_pos.mpr (mul_pos hc hk))
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with t ht ht'
  refine le_of_sq_le_sq ?_ (hn t)
  rw [mul_pow, Real.sq_sqrt (mul_pos hc hk).le, mul_assoc]
  exact (mul_le_mul_of_nonneg_left ht hc.le).trans (hq t ht')

theorem growth_diagonal (hB : 1 < B) (ha : 0 < α) (hh : 0 < h)
    (hg : Growth (fun t => ‖forecast ν (J_box h) t‖) B α)
    (hk : 0 < K)
    (hp : ∀ᶠ t : ℝ in atTop, K * ‖forecast ν (J_box h) (4*t)‖ ^ 2 ≤
      axialPair ν 0 (distance t) h h) :
    Growth (fun t => ‖forecast ν Mirror.diagonal_local t‖) B α := by
  obtain ⟨c,hc,_,he⟩ := forecast_lower
  exact growth_of_pair (P := fun t => axialPair ν 0 (distance t) h h)
    hB ha hg hk (pow_pos hc (2*h)) hp
    (fun t ht => (he ν h hh t ht _ (distance_lower ht)).1) (fun _ => norm_nonneg _)

theorem growth_face (hB : 1 < B) (ha : 0 < α) (hh : 0 < h)
    (hg : Growth (fun t => ‖forecast ν (Jface_box h) t‖) B α)
    (hk : 0 < K)
    (hp : ∀ᶠ t : ℝ in atTop, K * ‖forecast ν (Jface_box h) (4*t)‖ ^ 2 ≤
      facePair ν 0 (distance t) h h) :
    Growth (fun t => ‖forecast ν Mirror.face_local t‖) B α := by
  obtain ⟨c,hc,_,he⟩ := forecast_lower
  exact growth_of_pair (P := fun t => facePair ν 0 (distance t) h h)
    hB ha hg hk (pow_pos hc (2*h)) hp
    (fun t ht => (he ν h hh t ht _ (distance_lower ht)).2) (fun _ => norm_nonneg _)

theorem growth_diagonal_of_tail (hB : 1 < B) (ha : 0 < α)
    (hh : ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h ≥ h₀,
      Growth (fun t => ‖forecast ν (J_box h) t‖) B α ∧
      ∃ K > (0 : ℝ), ∀ᶠ t : ℝ in atTop, K * ‖forecast ν (J_box h) (4*t)‖ ^ 2 ≤
        axialPair ν 0 (distance t) h h) :
    Growth (fun t => ‖forecast ν Mirror.diagonal_local t‖) B α := by
  obtain ⟨h,hp,he⟩ := hh
  obtain ⟨hg,K,hk,hl⟩ := he h le_rfl
  exact growth_diagonal hB ha hp hg hk hl

theorem growth_face_of_tail (hB : 1 < B) (ha : 0 < α)
    (hh : ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h ≥ h₀,
      Growth (fun t => ‖forecast ν (Jface_box h) t‖) B α ∧
      ∃ K > (0 : ℝ), ∀ᶠ t : ℝ in atTop, K * ‖forecast ν (Jface_box h) (4*t)‖ ^ 2 ≤
        facePair ν 0 (distance t) h h) :
    Growth (fun t => ‖forecast ν Mirror.face_local t‖) B α := by
  obtain ⟨h,hp,he⟩ := hh
  obtain ⟨hg,K,hk,hl⟩ := he h le_rfl
  exact growth_face hB ha hp hg hk hl

end StressTensor.Route
end
