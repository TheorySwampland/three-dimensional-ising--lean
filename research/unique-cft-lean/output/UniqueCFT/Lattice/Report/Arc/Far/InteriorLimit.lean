module

public import UniqueCFT.Lattice.Report.Arc.Far.InteriorRate

/-! Choose the retained levels before slowing down the inner radius.
The error vanishes for every fixed pair of independent index shifts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Filter
open Rigidity.Profile (base_one)
open scoped Topology

variable {b : ℕ}

theorem interior_limit (hb : 2 ≤ b) (F : ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℕ → ℝ)
    (h : ∃ Q : ℕ, ∀ N : ℕ, ∃ D s : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n in atTop, ∀ r : ℕ, ((b:ℝ)^n)^N * |F n r - G D n r| ≤
        K * ((b:ℝ)^n)^Q * ((b:ℝ)^r)^s) :
    ∃ D : ℕ, ∀ᶠ d : ℕ in atTop, ∀ i j : ℕ,
      Tendsto (fun k : ℕ => F (k+i+j) (k/(d+1)+i) - G D (k+i+j) (k/(d+1)+i)) atTop (𝓝 0) := by
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨D,s,K,hK,he⟩ := hQ (Q+2)
  refine ⟨D,?_⟩
  filter_upwards [eventually_ge_atTop s] with d hd i j
  exact interior_shift_limit hb hK (fun n r => F n r - G D n r) he
    (hd.trans (Nat.le_succ _)) i j

theorem interior_position_limit {ι : Type*} (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (F : ℕ → ℕ → ι → ℝ) (G : ℕ → ℕ → ℕ → ι → ℝ)
    (P Q : ℕ → ι → Prop)
    (h : ∃ p : ℕ, ∀ N : ℕ, ∃ D s : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ n r : ℕ, ∀ x, 1 ≤ δ * (b:ℝ)^n → P n x → Q n x →
      ((b:ℝ)^n)^N * |F n r x - G D n r x| ≤ K * ((b:ℝ)^n)^p * ((b:ℝ)^r)^s)
    (x : ℕ → ι) (hp : ∀ᶠ n in atTop, P n (x n)) (hq : ∀ᶠ n in atTop, Q n (x n)) :
    ∃ D : ℕ, ∀ᶠ d : ℕ in atTop, ∀ i j : ℕ,
      Tendsto (fun k : ℕ => F (k+i+j) (k/(d+1)+i) (x (k+i+j)) -
        G D (k+i+j) (k/(d+1)+i) (x (k+i+j))) atTop (𝓝 0) := by
  refine interior_limit hb (fun n r => F n r (x n)) (fun D n r => G D n r (x n)) ?_
  obtain ⟨p,hp'⟩ := h
  refine ⟨p,fun N => ?_⟩
  obtain ⟨D,s,K,hK,he⟩ := hp' N
  refine ⟨D,s,K,hK,?_⟩
  filter_upwards [hp,hq,scale_large hb (1/δ)] with n hu hv hn r
  exact he n r (x n) ((div_le_iff₀' hδ).mp hn) hu hv

end UniqueCFT.Report.Arc.Far
end
