module

public import StressTensor.IsingIII.Fluctuation.Locality

/-! A spin read only when its positive and negative neighbors cancel
in each direction. This local variable has mean zero conditional on
all the other spins, at every temperature. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open QFTModel.Ising3D
open StressTensor.IsingIII.Fluctuation

/-- In this pattern the local Ising field vanishes. -/
def balanced (x : Site) (σ : SpinConfiguration) : Prop :=
  ∀ i : Fin 3, σ (x + Pi.single i 1) ≠ σ (x - Pi.single i 1)

instance (x : Site) (σ : SpinConfiguration) : Decidable (balanced x σ) := by
  unfold balanced
  infer_instance

def bit (x : Site) (σ : SpinConfiguration) : ℝ :=
  if balanced x σ then spinValue σ x else 0

/-- Indicator of a positive balanced spin. -/
def mark (x : Site) (σ : SpinConfiguration) : ℝ := if bit x σ = 1 then 1 else 0

private theorem local_continuous (x : Site) (f : ℝ → ℝ) :
    Continuous (fun σ => f (bit x σ)) := by
  let read (σ : SpinConfiguration) :=
    (σ x, (fun i : Fin 3 => σ (x + Pi.single i 1)), (fun i : Fin 3 => σ (x - Pi.single i 1)))
  let val (u : Bool × (Fin 3 → Bool) × (Fin 3 → Bool)) : ℝ :=
    if ∀ i : Fin 3, u.2.1 i ≠ u.2.2 i then (if u.1 then 1 else -1) else 0
  have hc : Continuous read := (continuous_apply x).prodMk
    ((continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _))
  exact (continuous_of_discreteTopology (f := f ∘ val)).comp hc

theorem continuous_bit (x : Site) : Continuous (bit x) := local_continuous x id

theorem continuous_mark (x : Site) : Continuous (mark x) :=
  local_continuous x (fun t => if t = 1 then 1 else 0)

theorem bit_toggle (x : Site) (σ : SpinConfiguration) :
    bit x (toggle {x} σ) = -bit x σ := by
  have h₁ (i : Fin 3) : x + Pi.single i 1 ≠ x := by
    intro h
    have := congrFun h i
    simp at this
  have h₂ (i : Fin 3) : x - Pi.single i 1 ≠ x := by
    intro h
    have := congrFun h i
    simp at this
  have he : balanced x (toggle {x} σ) ↔ balanced x σ := by
    simp only [balanced, toggle, Finset.mem_singleton, h₁, h₂, ite_false]
  by_cases h : balanced x σ <;> simp [bit, he, h, spinValue_toggle]

theorem bit_flip (x : Site) (σ : SpinConfiguration) :
    bit x (fun y => !(σ y)) = -bit x σ := by
  have he : balanced x (fun y => !(σ y)) ↔ balanced x σ := by simp [balanced]
  by_cases hb : balanced x σ
  · cases h : σ x <;> simp [bit, he, hb, spinValue, h]
  simp [bit, he, hb]

theorem abs_bit_le (x : Site) (σ : SpinConfiguration) : |bit x σ| ≤ 1 := by
  unfold bit
  split
  · cases h : σ x <;> simp [spinValue, h]
  simp

theorem close_back (x : Site) (i : Fin 3) : close x (x - Pi.single i 1) := by
  intro k
  simp only [Pi.sub_apply, Pi.single_apply]
  split <;> simp

theorem bit_local {x : Site} {σ τ : SpinConfiguration}
    (h : ∀ y, close x y → σ y = τ y) : bit x σ = bit x τ := by
  have he : balanced x σ ↔ balanced x τ := by
    simp only [balanced, h _ (close_step x _), h _ (close_back x _)]
  simp only [bit, he, spinValue, h _ (close_self x)]

theorem bit_fixed {x y : Site} (h : ¬close x y) (σ : SpinConfiguration) :
    bit x (toggle {y} σ) = bit x σ := by
  apply bit_local
  intro z hz
  have hn : z ≠ y := fun e => h (e ▸ hz)
  simp [toggle, hn]

end StressTensor.IsingIII.Score.Sparse
end
