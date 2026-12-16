module

public import UniqueCFT.Lattice.Report.Arc.Far.SampleSum

/-! Sum a finite-level expansion on the separated part of the grid.
The order is chosen before the spectral cutoff, which is uniform
over all tested insertions and all positions of the outer marks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Rigidity.Profile (Cutoff site)

namespace Entry

variable {J E : Type*} [Fintype J] [DecidableEq J] [Nontrivial J]
    {χ ζ : Position → ℝ} {r s : ℝ} {b A d : ℕ}

omit [DecidableEq J] [Nontrivial J] in
def lattice (b : ℕ) (χ ζ : Position → ℝ)
    (F : E → ℕ → Rigidity.Profile.Grid (J × Fin 3) → Site → ℝ)
    (V : E) (n : ℕ) (y : Rigidity.Profile.Grid (J × Fin 3)) (ε S : ℝ) :=
  ∑' u : Site, Rigidity.Profile.truncate χ ζ (site b n y) ε S (site b n u) * F V n y u

theorem sum_expansion
    (F : E → ℕ → Rigidity.Profile.Grid (J × Fin 3) → Site → ℝ)
    (T : ℝ → E → E) (P : E → Prop) (D : ℕ → Finset ℝ)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (hb : 2 ≤ b) (hd : 0 < d)
    (A p : ℕ)
    (hh : ∃ Q : ℕ, ∀ N : ℕ, ∃ l : ℕ, ∀ V : E, P V →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Entry J b A, i.point.R^N *
        |F V i.n i.y i.point.u - ∑ e ∈ D l, F (T e V) i.n i.y i.point.u| ≤ K * i.point.H^Q) :
    ∃ l : ℕ, ∀ V : E, P V → ∃ K : ℝ, 0 ≤ K ∧
      ∀ n (y : Rigidity.Profile.Grid (J × Fin 3)) (ε S : ℝ),
      let x := site b n y
      let H := (b:ℝ)^n
      0 < ε → ε ≤ S → H ≤ (H*ε)^d → s*S ≤ H^A →
      ‖x‖ + r*ε ≤ S → (r+1)*ε ≤ (Rigidity.Profile.separation J).val x →
      |lattice b χ ζ F V n y ε S -
        ∑ e ∈ D l, lattice b χ ζ F (T e V) n y ε S| ≤ K / H^p := by
  obtain ⟨Q,hQ⟩ := hh
  obtain ⟨l,hl⟩ := hQ (order A d p Q)
  refine ⟨l,fun V hv => ?_⟩
  obtain ⟨C,hc,he⟩ := hl V hv
  let G := fun n y u => ∑ e ∈ D l, F (T e V) n y u
  have hb' (i : Entry J b A) : i.point.R^(order A d p Q) *
      ‖F V i.n i.y i.point.u - G i.n i.y i.point.u‖ ≤ C*i.point.H^Q := by
    rw [Real.norm_eq_abs]
    exact he i
  obtain ⟨K,hK,hk⟩ := summed hχ hζ hb A d p Q hd (F V) G hc hb'
  refine ⟨K,hK,?_⟩
  intro n y ε S x H hε hs h₁ h₂ hx hv
  have ht := hk n y ε S hε hs h₁ h₂ hx hv
  unfold G at ht
  rw [sum_levels hζ hb (hε.trans_le hs) (D l) (fun e => F (T e V) n y),Real.norm_eq_abs] at ht
  exact ht

end Entry
end UniqueCFT.Report.Arc.Far
end
