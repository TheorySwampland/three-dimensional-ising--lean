module

public import UniqueCFT.Analysis.Normal.Analytic
public import UniqueCFT.Analysis.Normal.Compact

/-! A common compact range gives a pointwise cluster function for
every ultrafilter. The same ultrafilter determines its analytic
derivative without a choice depending on the direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Filter Set Metric
open scoped Topology

variable {J E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {Q : J → E → F} {V : Set E} {K : Set F}

theorem cluster (U : Ultrafilter J) (ho : IsOpen V)
    (hd : ∀ j, AnalyticOnNhd ℂ (Q j) V) (hk : IsCompact K)
    (hm : ∀ j, MapsTo (Q j) V K) :
    ∃ f : E → F, AnalyticOnNhd ℂ f V ∧ MapsTo f V K ∧
      (∀ x ∈ V, Tendsto (fun j => Q j x) U (𝓝 (f x))) ∧
      (∀ x ∈ V, ∀ v, Tendsto (fun j => fderiv ℂ (Q j) x v) U (𝓝 (fderiv ℂ f x v))) ∧
      ∀ x ∈ V, IsCompactOperator (fderiv ℂ f x) := by
  let f (x : E) := limUnder (U : Filter J) fun j => Q j x
  have ht (x) (hx : x ∈ V) : Tendsto (fun j => Q j x) U (𝓝 (f x)) := by
    obtain ⟨b,_,hb : Tendsto (fun j => Q j x) U (𝓝 _)⟩ :=
      hk.ultrafilter_le_nhds (U.map fun j => Q j x)
        (le_principal_iff.mpr (show {j | Q j x ∈ K} ∈ (U : Filter J) from
          Eventually.of_forall fun j => hm j hx))
    exact tendsto_nhds_limUnder ⟨b,hb⟩
  have hK : MapsTo f V K :=
    fun _ hx => hk.isClosed.mem_of_tendsto (ht _ hx) (.of_forall fun j => hm j hx)
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hk.isBounded
  have hb (j) (x) (hx : x ∈ V) := hM _ (hm j hx)
  have ha := analytic_limit ho hd hb ht
  exact ⟨f,ha,hK,ht,(limit_open ho (fun j => (hd j).differentiableOn) hb ht).2,
    fun x hx => compact_derivative (ho.mem_nhds hx) (ha x hx).differentiableAt hk hK⟩

end UniqueCFT.NormalFamily
end
