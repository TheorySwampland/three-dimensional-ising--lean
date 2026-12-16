module

public import UniqueCFT.Lattice.Report.Arc.Far.SampleLevels

/-! Include the lowest energy in the expansion even if it lies
beyond the chosen spectral cutoff. Subtracting that component leaves
every other coefficient unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Rigidity.Profile (Cutoff site)

namespace Entry

variable {J E : Type*} [Fintype J] [DecidableEq J] [Nontrivial J]
    {χ ζ : Position → ℝ} {r s : ℝ} {b A d : ℕ}

open scoped Classical

theorem sum_first [AddCommGroup E] (r₀ : ℝ)
    (F : E → ℕ → Rigidity.Profile.Grid (J × Fin 3) → Site → ℝ)
    (T : ℝ → E → E) (P : E → Prop) (D : ℕ → Finset ℝ)
    (hsub : ∀ X Y n y z, F (X-Y) n y z = F X n y z - F Y n y z)
    (hT : ∀ e, e ≠ r₀ → ∀ X, T e (X - T r₀ X) = T e X)
    (hp : ∀ X, P X → P (X - T r₀ X))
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
        ∑ e ∈ insert r₀ (D l), lattice b χ ζ F (T e V) n y ε S| ≤ K / H^p := by
  apply sum_expansion F T P (fun l => insert r₀ (D l)) hχ hζ hb hd A p
  obtain ⟨Q,hQ⟩ := hh
  refine ⟨Q,fun N => ?_⟩
  obtain ⟨l,hl⟩ := hQ N
  refine ⟨l,fun X hx => ?_⟩
  by_cases hi : r₀ ∈ D l
  · rw [Finset.insert_eq_of_mem hi]
    exact hl X hx
  obtain ⟨C,hC,hc⟩ := hl _ (hp X hx)
  refine ⟨C,hC,fun i => ?_⟩
  have hs :
      (∑ e ∈ D l, F (T e (X-T r₀ X)) i.n i.y i.point.u) =
      ∑ e ∈ D l, F (T e X) i.n i.y i.point.u := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hT e (fun hh => hi (hh ▸ he))]
  have hh' := hc i
  rw [hsub,hs] at hh'
  rw [Finset.sum_insert hi,←sub_sub]
  exact hh'

end Entry
end UniqueCFT.Report.Arc.Far
end
