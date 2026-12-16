module

public import UniqueCFT.Entropy.Curve.ProbeMean
public import UniqueCFT.Entropy.Pulse.Increment
import Mathlib.Tactic.Linarith

/-! Separated pair estimates needed for a mixed comparison. The larger
region needs only a lower estimate. At the smaller region the free
probe may be enlarged before taking the upper estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set Filter
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M D : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ}
    {S : Finset Site → Finset Site → ℝ} {P B Q C V X Y : Set ℂ}

def MixedLower (S : Finset Site → Finset Site → ℝ) (N : ℕ → ℝ)
    (Ω : H) (M D : Set ℂ → VonNeumannAlgebra H) (P B : Set ℂ) : Prop :=
  ∀ ⦃X : Set ℂ⦄, IsOpen X → Bornology.IsBounded X →
    Disjoint (closure X) (closure (P ∪ B)) →
    FiniteInfo Ω (M X) (join (M B) (D P)) ∧
    ∀ y < mutualInfo Ω (M X) (join (M B) (D P)), ∀ᶠ n in atTop, y < mixedPair S (N n) X B P

def MixedUpper (S : Finset Site → Finset Site → ℝ) (N : ℕ → ℝ)
    (Ω : H) (M D : Set ℂ → VonNeumannAlgebra H) (P B : Set ℂ) : Prop :=
  ∀ ⦃X Y : Set ℂ⦄, Window X → IsOpen Y → Bornology.IsBounded Y →
    closure X ⊆ Y → Disjoint (closure Y) (closure (P ∪ B)) →
    ∀ y > mutualInfo Ω (M Y) (join (M B) (D P)), ∀ᶠ n in atTop, mixedPair S (N n) X B P < y

structure ComparisonWindows (P B Q C V : Set ℂ) : Prop where
  first_record : Window P
  first_region : Window B
  second_record : Window Q
  second_region : Window C
  probe : IsOpen V
  bounded : Bornology.IsBounded V
  first : Disjoint V (P ∪ B)
  second : Disjoint V (Q ∪ C)

theorem away_of_inside {A : Set ℂ} (ho : IsOpen V) (hd : Disjoint V A)
    (hi : closure X ⊆ V) : Disjoint (closure X) (closure A) := by
  have hh : closure A ⊆ Vᶜ := closure_minimal (fun _ hz => disjoint_left.mp hd.symm hz)
    ho.isClosed_compl
  exact disjoint_left.mpr fun _ hx ha => hh ha (hi hx)

def incrementLimit (S : Finset Site → Finset Site → ℝ) (N : ℕ → ℝ)
    (P B Q C V : Set ℂ) :=
  liminf (fun n => ENNReal.ofReal (increment S (N n) P B Q C V)) atTop

theorem increment_bound {x : ℝ} (h : ∀ y < x, ∀ᶠ n in atTop, y < increment S (N n) P B Q C V) :
    ENNReal.ofReal x ≤ incrementLimit S N P B Q C V := by
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  have hn := ne_top_of_lt hz
  refine le_liminf_of_le (h := ?_)
  filter_upwards [h _ ((ENNReal.lt_ofReal_iff_toReal_lt hn).mp hz)] with n he
  exact (ENNReal.ofReal_toReal hn).symm.trans_le (ENNReal.ofReal_le_ofReal he.le)

variable (hN : ∀ n, 0 < N n) (he : ∀ s, S s ∅ = 0)
    (hw : ComparisonWindows P B Q C V) (hp : ProbeMonotone S P B Q C V)
    (h₁ : MixedUpper S N Ω M D P B) (h₂ : MixedLower S N Ω M D Q C)

include hN he hw hp h₁ h₂ in
theorem mixed_probe_bound (hx : IsOpen X) (hy : IsOpen Y) (hi : closure X ⊆ Y)
    (hj : closure Y ⊆ V) :
    ENNReal.ofReal (mutualInfo Ω (M X) (join (M C) (D Q)) -
      mutualInfo Ω (M Y) (join (M B) (D P))) ≤ incrementLimit S N P B Q C V := by
  have hy' := hw.bounded.subset (subset_closure.trans hj)
  have hx' := hy'.subset (subset_closure.trans hi)
  have hxw : Window X := ⟨hx.measurableSet,hx'⟩
  have hv := hi.trans (subset_closure.trans hj)
  apply increment_bound
  intro y hy₀
  obtain ⟨z,hz,hz'⟩ := exists_between hy₀
  have ht := (h₂ hx hx' (away_of_inside hw.probe hw.second hv)).2 _ ((lt_sub_iff_add_lt).mp hz')
  have hu := h₁ hxw hy hy' hi (away_of_inside hw.probe hw.first hj)
    (mutualInfo Ω (M Y) (join (M B) (D P)) + (z-y)) (lt_add_of_pos_right _ (sub_pos.mpr hz))
  filter_upwards [ht,hu] with n hn hn'
  apply lt_of_lt_of_le _ (hp (hN n) hxw (subset_closure.trans hv))
  rw [increment_mixed S (hN n) hw.first_record hw.first_region hw.second_record hw.second_region hxw he]
  linarith only [hn,hn',hz]

end UniqueCFT.Entropy.Sweep.Curve
end
