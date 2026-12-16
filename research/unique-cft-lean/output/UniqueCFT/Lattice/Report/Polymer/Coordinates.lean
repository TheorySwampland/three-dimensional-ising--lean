module

public import UniqueCFT.Lattice.Report.Polymer.Analytic
public import UniqueCFT.Lattice.Report.Polymer.Change
import Mathlib.Tactic.Positivity

/-! Pointwise analyticity and one common stronger weight suffice for
analyticity in the weaker norm. The finite truncations converge at an
explicit geometric rate, independently of the argument of the map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.Space

open QFTModel.Ising3D Set Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] {r s C : ℝ} [Fact (1 < r)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}

theorem analytic_controlled (a : A) (hs : r < s) {Q : E → Space A r}
    (ho : IsOpen V) (hf : ∀ x, AnalyticOnNhd ℂ (fun u => read r x (Q u)) V)
    (hb : ∀ u ∈ V, Controlled s (fun x => read r x (Q u)) C) :
    AnalyticOnNhd ℂ Q V := by
  let T (j : ℕ) (u : E) := display r a (around 0 j) (fun x => read r x (Q u))
  have he (j u x) : read r x (T j u) = read r (Radial.cut a j x) (Q u) :=
    read_display _ _ _ _
  have ha (j : ℕ) : AnalyticOnNhd ℂ (T j) V :=
    display_analytic r a (around 0 j) (f := fun u x => read r x (Q u)) hf
  have hr : 1 < r := Fact.out
  have hp := zero_lt_one.trans hr
  have hh (j u) (hu : u ∈ V) : ‖T j u‖ ≤ C := by
    apply ((T j u).controlled C).mp
    simp_rw [he]
    exact ((hb u hu).precompose (Radial.cut a j)
      (fun _ _ _ h => cut_uses a j h)).smaller hp.le hs.le
  refine NormalFamily.analytic_limit (l := (atTop : Filter ℕ)) ho ha hh ?_
  intro u hu
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp.le (hp.trans hs).le)
    ((div_lt_one (hp.trans hs)).mpr hs)).const_mul (2*C)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) ht
  rw [dist_comm,dist_eq_norm]
  apply ((Q u-T j u).controlled _).mp
  simp_rw [map_sub,he]
  exact (hb u hu).tail hr hs a j

theorem pack_analytic (a : A) (hs : r < s) {f : E → (Site → A) → ℂ}
    (ho : IsOpen V) (hf : ∀ x, AnalyticOnNhd ℂ (fun u => f u x) V)
    (hb : ∀ u ∈ V, Controlled s (f u) C) :
    AnalyticOnNhd ℂ (fun u => pack r (f u)) V := by
  have he (u) (hu : u ∈ V) (x) : read r x (pack r (f u)) = f u x :=
    read_pack ((hb u hu).smaller (zero_le_one.trans (lower r)) hs.le) _
  refine analytic_controlled a hs (C := C) ho ?_ ?_
  · intro x u hu
    refine (hf x u hu).congr ?_
    filter_upwards [ho.mem_nhds hu] with v hv
    exact (he v hv x).symm
  intro u hu
  simp_rw [he u hu]
  exact hb u hu

end UniqueCFT.Report.Polymer.Space
end
