module

public import UniqueCFT.Lattice.Report.BlockApproximation
public import UniqueCFT.Lattice.Report.Response.Orbit.Record
import Mathlib.Tactic.Linarith

/-! Convergence of the one-site conditionals implies convergence of
the full letter table. It suffices to know the conditionals on finite
modifications of any one fixed exterior configuration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Orbit

open Filter QFTModel.Ising3D
open Instrument (entry region restrictReading)
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {O : Orbit P s n} {a : Site → P.menu.A}

/-- Pointwise convergence of the true single-letter conditionals. -/
def Settles (O : Orbit P s n) : Prop :=
  ∀ i x b, ∃ c : ℝ, Tendsto (fun k => ((O.state k).conditional i x).mass b) atTop (𝓝 c)

/-- Only a countable family of evaluations is needed. -/
def SettlesOn (O : Orbit P s n) (a : Site → P.menu.A) : Prop :=
  ∀ S : Finset Site, ∀ z, ∃ c : ℝ, Tendsto
    (fun k => entry (O.state k).conditional S a z) atTop (𝓝 c)

theorem Settles.on_table (h : O.Settles) (a : Site → P.menu.A) : O.SettlesOn a :=
  fun S z => h z.1.val (Instrument.overwrite S a z.2.1) z.2.2

theorem SettlesOn.region_mean (h : O.SettlesOn a) (S : Finset Site)
    (anchor : ↥S → P.menu.A) (f : (↥S → P.menu.A) → ℝ) :
    ∃ c : ℝ, Tendsto (fun k => (region (O.state k).conditional S a anchor).mean f) atTop (𝓝 c) := by
  choose q hq using h S
  have ht : Tendsto (fun k => entry (O.state k).conditional S a) atTop (𝓝 q) :=
    tendsto_pi_nhds.mpr hq
  have hp : Brook.Positive q := by
    intro z
    apply (half_pos P.menu.pos).trans_le
    exact ge_of_tendsto (hq z) (.of_forall fun k => (O.state k).conditional_lower _ _ _)
  refine ⟨(Brook.law q hp anchor).mean f, ?_⟩
  exact tendsto_finsetSum _ fun y _ =>
    (((hp.mass_analytic anchor y).continuousAt.tendsto).comp ht).mul_const (f y)

theorem SettlesOn.converges (h : O.SettlesOn a) : O.Converges := by
  intro m x
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have he : 0 < ε / 4 := by positivity
  obtain ⟨d, _, hd⟩ := exists_shield ν he
  let S := buffer d (m+1)
  let anchor := S.restrict a
  let f := restrictReading (buffer_subset d (Nat.le_succ m))
    (fun y => if y = x then (1:ℝ) else 0)
  let u := fun k => (region (O.state k).conditional S a anchor).mean f
  obtain ⟨c,hc⟩ := h.region_mean S anchor f
  have hu : Tendsto u atTop (𝓝 c) := hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu _ he)
  have hclose (k) (hk : N ≤ k) : |(O.law m k).mass x - c| < ε / 2 := by
    have hx : |u k - (O.law m k).mass x| ≤ ε / 4 :=
      (O.state k).central_atom hd he x a anchor
    have ht := hN k hk
    rw [Real.dist_eq] at ht
    apply (abs_sub_le _ (u k) _).trans_lt
    rw [abs_sub_comm ((O.law m k).mass x)]
    linarith only [hx,ht]
  refine ⟨N, fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  apply (abs_sub_le _ c _).trans_lt
  rw [abs_sub_comm c]
  linarith only [hclose i hi, hclose j hj]

theorem Settles.converges (h : O.Settles) : O.Converges := by
  obtain ⟨b⟩ := (((O.state 0).copies 0).kernel (fun _ => false)).nonempty
  exact (h.on_table (fun _ => b)).converges

end UniqueCFT.Report.Orbit
end
