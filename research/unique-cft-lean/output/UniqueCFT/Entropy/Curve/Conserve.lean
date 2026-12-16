module

public import UniqueCFT.Entropy.Curve.Lower
import Mathlib.Tactic.Linarith

/-! Equality of a finite sum and lower semicontinuity of its terms
gives the individual limits. Formulating the statement for the extended
charges also rules out hidden infinite contributions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Filter
open scoped Topology ENNReal

structure LowerCost (f : ℕ → ℝ) (a : ℝ≥0∞) : Prop where
  nonneg : ∀ᶠ n in atTop, 0 ≤ f n
  lower : a ≤ liminf (fun n => ENNReal.ofReal (f n)) atTop

def Converges (f : ℕ → ℝ) (a : ℝ≥0∞) : Prop :=
  a ≠ ⊤ ∧ Tendsto f atTop (𝓝 a.toReal)

variable {a b : ℝ≥0∞} {f g : ℕ → ℝ}

theorem LowerCost.eventually_lt (h : LowerCost f a) (ha : a ≠ ⊤)
    {y : ℝ} (hy : y < a.toReal) : ∀ᶠ n in atTop, y < f n := by
  rcases lt_or_ge y 0 with hn|hn
  · exact h.nonneg.mono fun _ he => hn.trans_le he
  have ht := (ENNReal.ofReal_lt_iff_lt_toReal hn ha).mpr hy
  filter_upwards [eventually_lt_of_lt_liminf (ht.trans_le h.lower)] with n he
  have hz := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top).mp he
  rwa [ENNReal.toReal_ofReal hn] at hz

theorem LowerCost.left (hf : LowerCost f a) (hg : LowerCost g b)
    (h : Converges (fun n => f n + g n) (a+b)) : Converges f a := by
  obtain ⟨hab,ht⟩ := h
  obtain ⟨ha,hb⟩ := ENNReal.add_ne_top.mp hab
  rw [ENNReal.toReal_add ha hb] at ht
  refine ⟨ha,tendsto_order.mpr ⟨fun _ hy => hf.eventually_lt ha hy,?_⟩⟩
  intro y hy
  let d := (y-a.toReal)/3
  have hd : 0 < d := div_pos (sub_pos.mpr hy) (by norm_num)
  filter_upwards [ht.eventually_lt_const (lt_add_of_pos_right _ hd),
    hg.eventually_lt hb (sub_lt_self _ hd)] with n hn hn'
  unfold d at hn hn'
  linarith only [hn,hn',hy]

theorem LowerCost.split (hf : LowerCost f a) (hg : LowerCost g b)
    (h : Converges (fun n => f n + g n) (a+b)) : Converges f a ∧ Converges g b := by
  refine ⟨hf.left hg h,hg.left hf ?_⟩
  simpa only [add_comm] using h

theorem Converges.add (hf : Converges f a) (hg : Converges g b) :
    Converges (fun n => f n + g n) (a+b) :=
  ⟨ENNReal.add_ne_top.mpr ⟨hf.1,hg.1⟩,by
    rw [ENNReal.toReal_add hf.1 hg.1]
    exact hf.2.add hg.2⟩

theorem Converges.congr (hf : Converges f a) (he : f =ᶠ[atTop] g) (hab : a = b) :
    Converges g b :=
  hab ▸ (show Converges g a from ⟨hf.1,hf.2.congr' he⟩)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ} {S : Finset Site → ℝ}
    {B U V : Set ℂ}

theorem Lower.cost (h : Lower S N Ω M B U V) (hs : Submodular S) (hN : ∀ n, 0 < N n)
    (hw : Windows B U V) :
    LowerCost (fun n => reading S (N n) B U V) (charge Ω M B U V) :=
  ⟨.of_forall fun n => reading_nonneg hs (hN n) hw.base_window hw.left_window hw.right_window hw.gap,h⟩

theorem Transfers.converges (h : Transfers S N Ω M B U V) :
    Converges (fun n => reading S (N n) B U V) (charge Ω M B U V) := h

end UniqueCFT.Entropy.Sweep.Curve
end
