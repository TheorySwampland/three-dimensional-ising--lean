module

public import UniqueCFT.Lattice.Report.Arc.Separation.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Radii for a separated reading. At the finitely many shorter
distances the second probe can be set to zero. The same polynomial
degree controls these exceptional separations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {ι : Type*} {s : Scale ι} {Y A : Type} [CommRing A] [Algebra ℝ A]
    {l r : ι → ℕ} {u v : ι → Site} {n M : ℕ}

def factor (n M : ℕ) := 2*(n*M)+n+2
def width (n M : ℕ) (r : ℕ) := r / factor n M

theorem factor_pos (n M : ℕ) : 0 < factor n M := by unfold factor; omega

theorem near.width (hr : near s r) (n M : ℕ) :
    near s (fun i => Separation.width n M (r i)) := by
  obtain ⟨K,hK,hk⟩ := hr
  refine ⟨K*(factor n M:ℝ),by positivity,fun i => (hk i).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  have he : 1+r i ≤ factor n M*(1+Separation.width n M (r i)) := by
    unfold Separation.width
    rw [Nat.mul_add,Nat.mul_one]
    have h := Nat.mod_add_div (r i) (factor n M)
    have hu := Nat.mod_lt (r i) (factor_pos n M)
    omega
  exact_mod_cast he

theorem Short.width (hr : Short s r) (n M : ℕ) :
    Short s (fun i => Separation.width n M (r i)) :=
  hr.mono fun _ => Nat.div_le_self _ _

theorem near.lower {M : ℕ} (hl : near s l) (hm : 0 < M) :
    near s (fun i => M*(l i+1)) :=
  hl.mono fun _ => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hm)

theorem Short.lower (hl : Short s l) (M : ℕ) : Short s (fun i => M*(l i+1)) :=
  (hl.add (Short.const s 1)).mul M

theorem inside_width {r : ℕ} (hl : 0 < width n M r) :
    size n (M*(width n M r+1)) + width n M r < r := by
  let k := width n M r
  have ht : factor n M*k ≤ r := Nat.mul_div_le r (factor n M)
  have h₁ := Nat.le_mul_of_pos_right (n*M) hl
  have h₂ := Nat.le_mul_of_pos_right n hl
  unfold factor at ht
  unfold size
  change n*(M*(k+1))+n/2+k < r
  rw [←Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc] at ht
  change n*M ≤ n*M*k at h₁
  change n ≤ n*k at h₂
  change 0 < k at hl
  omega

def shield (l : ℕ) (g : A ⊗[ℝ] ↥(localized Y)) := if l = 0 then 0 else g

theorem shield_rows {G : ι → A ⊗[ℝ] ↥(localized Y)}
    (h : s.Rows G) (l : ι → ℕ) : s.Rows (fun i => shield (l i) (G i)) := by
  intro b p
  refine (h b p).mono fun i => ?_
  by_cases hl : l i = 0
  · simp only [shield,hl,ite_true,map_zero,abs_zero]; exact abs_nonneg _
  simp only [shield,ite_eq_right hl,le_refl]

theorem shield_error {G : ι → A ⊗[ℝ] ↥(localized Y)}
    (h : s.coarse.Rows G) (hl : near s l) : s.Rows (fun i => G i - shield (l i) (G i)) := by
  obtain ⟨K,hK,hk⟩ := hl
  refine (h.sub (shield_rows h l)).small hK fun i hi => ?_
  by_cases he : l i = 0
  · simpa only [he,Nat.cast_zero,add_zero,mul_one] using hk i
  exact (hi (by rw [shield,ite_eq_right he,sub_self])).elim

theorem ReadsBox.shield {m : ℕ} {G : A ⊗[ℝ] ↥(localized Y)}
    (h : ReadsBox m G) (l : ℕ) : ReadsBox m (Separation.shield l G) := by
  rw [Separation.shield]
  split
  · exact fun _ _ _ => by rw [map_zero,map_zero]
  exact h

theorem shield_outside {r : ℕ} {F : A ⊗[ℝ] ↥(localized Y)}
    (hf : ReadsBox (width n M r) F) (u v : Site) (hu : r ≤ latticeRadius (v-u)) :
    Outside u (size n (M*(width n M r+1)))
      (shield (width n M r) (shiftA A Y v F)) := by
  rcases (width n M r).eq_zero_or_pos with he|he
  · rw [shield,ite_eq_left he]
    exact fun _ _ _ => by rw [map_zero,map_zero]
  rw [shield,ite_eq_right he.ne']
  exact hf.outside v u ((inside_width he).trans_le hu)

end UniqueCFT.Report.Arc.Separation
end
