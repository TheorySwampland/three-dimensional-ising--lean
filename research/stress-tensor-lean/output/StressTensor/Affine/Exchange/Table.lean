module

public import StressTensor.Affine.Exchange.FrameBound
public import StressTensor.Local.Activate.Level

/-! Actual masks, intensities and locality of a one-label replacement.
The upper and lower detector bounds hold uniformly in the strength order. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D Locality
open UniqueCFT.Sharp (amplitude amplitude_pos)
open UniqueCFT.Overlap (varianceScale)
open StressTensor.Local.Activate (schedule dose_lower dose_upper)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

def Dosed (ν : CriticalState) (s t : ℕ) (α : ℝ) : Prop :=
  ∀ a : ℝ, a = amplitude ν s ∨ a = amplitude ν t →
    a^2 ≤ 27 / varianceScale ν t ∧ 0 ≤ a ∧ α ≤ varianceScale ν t * a^2

theorem exists_dosed (ν : CriticalState) :
    ∃ α : ℝ, 0 < α ∧ ∀ s t : ℕ, 0 < s → s ≤ t → t ≤ 3*s → Dosed ν s t α := by
  obtain ⟨α,hα,hd⟩ := dose_lower ν
  refine ⟨α,hα,?_⟩
  intro s t hs hst ht a ha
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
  have ht' : (t:ℝ) ≤ 3*s := by exact_mod_cast ht
  let I := Label ∅ t 0
  let : Nonempty (Label ∅ t 0) := ⟨origin ∅ t 0⟩
  have he : ∃ Q : Finset I, schedule ν ∅ s t 0 Q 0 = a := by
    have hm : schedule ν ∅ s t 0 ∅ 0 = min (amplitude ν s) (amplitude ν t) := by
      rw [schedule, level_empty]
    have hx : schedule ν ∅ s t 0 Finset.univ 0 = max (amplitude ν s) (amplitude ν t) := by
      rw [schedule, level_full]
    rcases le_total (amplitude ν s) (amplitude ν t) with hl|hl
    · rw [min_eq_left hl] at hm
      rw [max_eq_right hl] at hx
      exact ha.elim (fun h => ⟨∅, hm.trans h.symm⟩) (fun h => ⟨Finset.univ, hx.trans h.symm⟩)
    rw [min_eq_right hl] at hm
    rw [max_eq_left hl] at hx
    exact ha.elim (fun h => ⟨Finset.univ,hx.trans h.symm⟩) (fun h => ⟨∅,hm.trans h.symm⟩)
  obtain ⟨Q,hQ⟩ := he
  have hn : 0 ≤ a := ha.elim
    (fun h => (amplitude_pos ν hs').le.trans_eq h.symm)
    (fun h => (amplitude_pos ν (hs'.trans_le hst')).le.trans_eq h.symm)
  refine ⟨?_,hn,?_⟩
  · rw [← hQ]
    exact dose_upper ν hs' hst' ht' Q 0
  rw [← hQ]
  exact hd s t (by exact_mod_cast hs) hst' _ _ Q 0

variable {ν : CriticalState} {s t : ℕ} {α : ℝ} (m : Mode)
    (p q : Frame t) {D E : Finset Site} {x y : Site}

def setting (ν : CriticalState) (m : Mode) (s : ℕ) (p q : Frame t)
    (D : Finset Site) (x y : Site) (P : Finset (p.Label D x)) (Q : Finset (q.Label D y)) :
    Setting D :=
  match m with
  | .grid => ⟨strength ν s,visible D (p.label D x) P ∩ visible D (q.label D y) Q⟩
  | .upgrade => ⟨level (q.label D y) (low ν s t) (high ν s t) Q,visible D (p.label D x) P⟩

variable (P : Finset (p.Label D x)) (Q : Finset (q.Label D y))

theorem setting_table :
    table ν m D s t (p.label D x) (q.label D y) P Q =
      centered ν D (setting ν m s p q D x y P Q).b (setting ν m s p q D x y P Q).mask := by
  cases m <;> rfl

theorem setting_valid (hd : Dosed ν s t α) :
    Valid ν t α 27 (setting ν m s p q D x y P Q) := by
  have hc (i : Site) : (setting ν m s p q D x y P Q).b i = amplitude ν s ∨
      (setting ν m s p q D x y P Q).b i = amplitude ν t := by
    cases m
    · exact Or.inl rfl
    simp only [setting, level, low, high]
    split <;> split <;> first | exact min_choice _ _ | exact max_choice _ _
  exact ⟨fun i => (hd _ (hc i)).1, fun i _ => (hd _ (hc i)).2.1,
    fun i _ => (hd _ (hc i)).2.2⟩

theorem far_label (i : ↥D) (h : 3*t < latticeRadius (i.val-x)) :
    p.label D x i ≠ p.origin D x := fun he => not_le.mpr h (p.radius D x i he)

theorem change_row :
    Change (setting ν m s p q D x y P Q)
      (setting ν m s p q D x y (insert (p.origin D x) P) Q) x t := by
  intro i hi
  have he := far_label p i hi
  cases m <;> simp [setting, visible, he]

theorem change_column :
    Change (setting ν m s p q D x y P Q)
      (setting ν m s p q D x y P (insert (q.origin D y) Q)) y t := by
  intro i hi
  have he := far_label q i hi
  cases m
  · simp [setting, visible, he]
  exact ⟨by simp only [setting, level_apply, Finset.mem_insert, he, false_or], Iff.rfl⟩

theorem setting_restrict (h : E ⊆ D) :
    Restricts (setting ν m s p q D x y P Q)
      (setting ν m s p q E x y (restrictMask (p.embed h x) P)
        (restrictMask (q.embed h y) Q)) h := by
  intro i
  have he : level (q.label D y) (low ν s t) (high ν s t) Q i.val =
      level (q.label E y) (low ν s t) (high ν s t) (restrictMask (q.embed h y) Q) i.val := by
    rw [level_apply _ _ _ _ (⟨i.val,h i.property⟩ : ↥D), level_apply _ _ _ _ i]
    simp only [mem_restrictMask, q.embed_label]
  cases m
  · simp [setting, visible, p.embed_label, q.embed_label]
  exact ⟨he, by simp [setting, visible, p.embed_label]⟩

end StressTensor.Affine.Exchange
end
