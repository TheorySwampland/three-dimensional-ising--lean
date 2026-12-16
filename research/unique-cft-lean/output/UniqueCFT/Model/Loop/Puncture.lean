module

public import UniqueCFT.Model.Loop.ExactUnion
public import UniqueCFT.Model.Loop.Dual
import Mathlib.Topology.Connected.Clopen

/-! A compact hole can be retained while enlarging its surrounding
region. The exterior charge is finite because the hole already lies
strictly inside the smaller region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.PulseWord.Algebra Entropy.Sweep Spectrum Set Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {P D X : Set ℂ}

theorem puncture_outside (hx : IsOpen X) (cv : CurveCover (frontier X)) :
    planeNet (completedGround hμ hR).net (closure (P \ closure X))ᶜ =
      join (planeNet (completedGround hμ hR).net (closure P)ᶜ)
        (planeNet (completedGround hμ hR).net X) := by
  apply curve_join hμ hR isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl hx
    (compl_subset_compl.mpr (closure_mono sdiff_subset))
  · have h : closure (P \ closure X) ⊆ Xᶜ :=
      closure_minimal (fun _ hz hx => hz.2 (subset_closure hx)) hx.isClosed_compl
    exact fun _ hx hz => h hz hx
  apply cv.mono
  have h : closure P ⊆ closure (P \ closure X) ∪ closure X := by
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro z hz
    by_cases h : z ∈ closure X
    · exact .inr h
    exact .inl (subset_closure ⟨hz,h⟩)
  intro z hz
  have hp : z ∈ closure P := by_contra fun hn => hz.2 (.inl hn)
  exact ⟨(h hp).resolve_left hz.1,fun hi => hz.2 (.inr (interior_subset hi))⟩

theorem exact_puncture (hp : IsOpen P) (hd : IsOpen D) (hx : IsOpen X)
    (hb : Bornology.IsBounded D) (hi : P ⊆ D) (hc : closure X ⊆ P)
    (cv : CurveCover (frontier X))
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) P)
    (hg : Curve.Exact (planeNet (completedGround hμ hR).net) D)
    (hk : Curve.Exact (planeNet (completedGround hμ hR).net) (P \ closure X)) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (D \ closure X) := by
  rcases X.eq_empty_or_nonempty with h₀ | hn
  · simpa only [h₀,closure_empty,sdiff_empty] using hg
  let M := planeNet (completedGround hμ hR).net
  have hm := completed_local hμ hR
  have v := vacuum_information R
  have hxp := subset_closure.trans hc
  have hbx := hb.subset (hxp.trans hi)
  have hpn := hn.mono hxp
  have hq : (P \ closure X).Nonempty := by
    by_contra h
    have he' : P = closure X := Subset.antisymm
      (fun z hz => by_contra fun he => h ⟨z,hz,he⟩) hc
    have ht : IsClopen P := ⟨he'.symm ▸ isClosed_closure,hp⟩
    exact hbx.isCompact_closure.ne_univ (he'.symm.trans (ht.eq_univ hpn))
  have h₁ := Notch.plane_cyclic (completedGround hμ hR) _ (hp.sdiff isClosed_closure) hq
  have h₂ := Notch.plane_cyclic (completedGround hμ hR) _ hx hn
  have h₃ := Curve.bounded_test (completedGround hμ hR) hm hx hbx
  have h₄ : Apart (M (D \ closure X)) (M X) :=
    hm.locality (disjoint_left.mpr fun _ hz hw => hz.2 (subset_closure hw))
  have h₅ : Apart (M (closure P)ᶜ) (M X) :=
    hm.locality (disjoint_left.mpr fun _ hz hw => hz (subset_closure (hxp hw)))
  have h₆ : M (P \ closure X) = cap (M (closure P)ᶜ) (M X) := by
    rw [cap,← puncture_outside hμ hR hx cv]
    exact (hk.eq hm).symm
  have h₇ : join (M (P \ closure X)) (M X) = (M (closure P)ᶜ).commutant := by
    rw [join_comm,← split_curve hμ hR hp hx hxp cv]
    exact (he.eq hm).symm
  have h₈ : join (M (D \ closure X)) (M X) = (M (closure D)ᶜ).commutant := by
    rw [join_comm,← split_curve hμ hR hd hx (hxp.trans hi) cv]
    exact (hg.eq hm).symm
  have hf := (completed_exterior_finite hμ hR X P hx hbx hp hpn hc).mono v.unit le_rfl
    (hm.locality (show Disjoint (closure P)ᶜ P from
      disjoint_left.mpr fun _ hz hw => hz (subset_closure hw)))
  have hf' : chargeAt (vacuum R) (M (closure D)ᶜ) (M (closure P)ᶜ) (M X) ≠ ⊤ := by
    rw [hf.charge_inclusion v.unit v.recovery (hm.matrix _ hx hbx)
      (hm.isotone (compl_subset_compl.mpr (closure_mono hi))) h₅]
    exact ENNReal.ofReal_ne_top
  have hh := spatial_expand v.unit (hm.isotone (sdiff_subset_sdiff_left hi)) h₄ h₁ h₂ h₃
    h₅ h₆ h₇ h₈ hf'
  unfold Curve.Exact
  rw [puncture_outside hμ hR hx cv]
  exact hh.symm.le

end UniqueCFT.GNS
end
