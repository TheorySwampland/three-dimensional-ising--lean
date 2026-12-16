module

public import UniqueCFT.Analysis.Rigidity.Profile.Band
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds on translated differences near a family of nested cells.
One higher difference controls the discrepancy between successive
levels. The comparison is uniform in the selected cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

abbrev Table (ι J V : Type*) := J → ℕ → Grid ι → V

variable {ι J V : Type*} {b : ℕ} [NormedAddCommGroup V] {t : Tower ι J b}
    {a : ℝ} {f : Table ι J V} {l : List ι}

def defect (b : ℕ) (f : Table ι J V) : Table ι J V :=
  fun j n z => f j (n+1) (b • z) - f j n z

def Decay (t : Tower ι J b) (a : ℝ) (f : Table ι J V) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j n y, Band m (t.node j n) y → ‖f j n y‖ ≤ C*a^n

def Initial (t : Tower ι J b) (f : Table ι J V) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j y, Band m (t.node j 0) y → ‖f j 0 y‖ ≤ C

theorem Decay.initial (h : Decay t a f) : Initial t f := by
  intro m
  obtain ⟨C,hc,hu⟩ := h m
  exact ⟨C,hc,fun j y hy => by simpa only [pow_zero,mul_one] using hu j 0 y hy⟩

variable [DecidableEq ι]

def delta (l : List ι) (f : Table ι J V) : Table ι J V := fun j n => diff l (f j n)

theorem delta_append (l k : List ι) (f : Table ι J V) :
    delta (l++k) f = delta l (delta k f) := by
  funext j n
  exact diff_append _ _ _

theorem Decay.further (h : Decay t a f) (l : List ι) : Decay t a (delta l f) := by
  intro m
  obtain ⟨C,hc,hu⟩ := h (m+l.length)
  refine ⟨2^l.length*C,by positivity,fun j n y hy => ?_⟩
  rw [mul_assoc]
  exact diff_bound l (fun z hz => hu j n z (hy.extend hz))

theorem Initial.further (h : Initial t f) (l : List ι) : Initial t (delta l f) := by
  intro m
  obtain ⟨C,hc,hu⟩ := h (m+l.length)
  exact ⟨2^l.length*C,by positivity,fun j _ hy =>
    diff_bound l (fun z hz => hu j z (hy.extend hz))⟩

variable [Fintype ι] [NormedSpace ℝ V]

theorem cost (ha : 0 ≤ a) (he : Decay t a (defect b f))
    (hh : ∀ i, Decay t a (delta (i::l) f)) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j n x y, Band m (t.node j n) x → Block b (b • x) y →
      ‖delta l f j (n+1) y - ((b:ℝ)^l.length)⁻¹ • delta l f j n x‖ ≤ K*a^n := by
  obtain ⟨D,hd,hD⟩ := he (m+l.length)
  choose c hc hC using fun i => hh i (b*m+b+width b l)
  let C := ∑ i, c i
  have hcn : 0 ≤ C := Finset.sum_nonneg fun i _ => hc i
  refine ⟨2*(Fintype.card ι : ℝ)*(width b l*(C*a)) + 2^l.length*D,by positivity,?_⟩
  intro j n x y hx hy
  have hw (i : ι) (z : Grid ι) (hz : Block (width b l) (b • x) z) :
      ‖diff (i::l) (f j (n+1)) z‖ ≤ C*a^(n+1) :=
    (hC i j (n+1) z (hx.fine (t.nested j n) hz)).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hc i)
        (Finset.mem_univ i)) (pow_nonneg ha _))
  refine (refinement l (lt_of_lt_of_le (by decide : 0 < 2) t.base) hy
    (by positivity : 0 ≤ C*a^(n+1)) (by positivity : 0 ≤ D*a^n) hw
    (g := f j n) (fun z hz => hD j n z (hx.extend hz))).trans_eq ?_
  ring

end UniqueCFT.Rigidity.Profile
end
