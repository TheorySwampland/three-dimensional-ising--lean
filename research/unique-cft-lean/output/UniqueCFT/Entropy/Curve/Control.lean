module

public import UniqueCFT.Entropy.Curve.PinAverage

/-! An estimate for the lattice boxes with an integrable limiting
upper bound. No thermodynamic limit is required of a conditional
information at a reversed, possibly unbounded, intermediate cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open MeasureTheory Filter
open scoped Topology

def Control (F : Circle × ℂ → ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ E : Circle × ℂ → ℝ, Integrable E law ∧ (∫ ω, E ω ∂law) ≤ c ∧
    ∀ᵐ ω ∂law, ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (E ω)) ∧ ∀ n, F ω n ≤ f n

namespace Control

variable {F G : Circle × ℂ → ℕ → ℝ} {c d : ℝ}

theorem const (c : ℝ) : Control (fun _ _ => c) c :=
  ⟨fun _ => c,integrable_const _,by rw [integral_const,probReal_univ,one_smul],
    .of_forall fun _ => ⟨fun _ => c,tendsto_const_nhds,fun _ => le_rfl⟩⟩

theorem weaken (h : Control F c) (hc : c ≤ d) : Control F d := by
  obtain ⟨E,he,hi,ht⟩ := h
  exact ⟨E,he,hi.trans hc,ht⟩

theorem mono (h : Control F c) (hg : ∀ᵐ ω ∂law, ∀ n, G ω n ≤ F ω n) : Control G c := by
  obtain ⟨E,he,hi,ht⟩ := h
  refine ⟨E,he,hi,?_⟩
  filter_upwards [ht,hg] with ω hw hv
  obtain ⟨f,hf,h⟩ := hw
  exact ⟨f,hf,fun n => (hv n).trans (h n)⟩

theorem add (h : Control F c) (k : Control G d) :
    Control (fun ω n => F ω n + G ω n) (c + d) := by
  obtain ⟨E,he,hi,ht⟩ := h
  obtain ⟨D,hd,hj,hu⟩ := k
  refine ⟨fun ω => E ω + D ω,he.add hd,?_,?_⟩
  · rw [integral_add he hd]
    exact add_le_add hi hj
  filter_upwards [ht,hu] with ω hw hv
  obtain ⟨f,hf,h₁⟩ := hw
  obtain ⟨g,hg,h₂⟩ := hv
  exact ⟨fun n => f n + g n,hf.add hg,fun n => add_le_add (h₁ n) (h₂ n)⟩

theorem sum {J : Finset ℕ} {H : ℕ → Circle × ℂ → ℕ → ℝ} (h : ∀ i ∈ J, Control (H i) c) :
    Control (fun ω n => ∑ i ∈ J, H i ω n) (J.card * c) := by
  induction J using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i J hi ih =>
    have hs := (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    simp only [Finset.sum_insert hi]
    exact hs

theorem limit (h : Control F c) {G : Circle × ℂ → ℝ} (hg : Integrable G law)
    (ht : ∀ ω, Tendsto (F ω) atTop (𝓝 (G ω))) : (∫ ω, G ω ∂law) ≤ c := by
  obtain ⟨E,he,hi,hu⟩ := h
  refine le_trans (integral_mono_ae hg he ?_) hi
  filter_upwards [hu] with ω hw
  obtain ⟨f,hf,h⟩ := hw
  exact le_of_tendsto_of_tendsto (ht ω) hf (.of_forall h)

end Control
end UniqueCFT.Entropy.Sweep.Curve
end
