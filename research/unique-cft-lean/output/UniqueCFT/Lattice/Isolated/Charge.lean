module

public import UniqueCFT.Lattice.Isolated.Transfer
public import UniqueCFT.Entropy.Isolated.Extension

/-! Removing both auxiliary windows from the tangent comparison.
Continuity of exterior information for an increasing exclusion region
is used only on a fixed compactly separated probe. The positive
reading then exhausts this same probe from within. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep PulseWord.Algebra Planar
open Entropy.Isolated (eraseCost eraseCost_mono ExteriorFinite remove_inner)
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter Set
open scoped ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {a N : ℕ → ℝ} {μ : FieldLaw}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (v : Vacuum (vacuum globalGerm μ.toMeasure)) {X A₀ A B : Set ℂ}

def deletionLimit (ν : CriticalState) (N : ℕ → ℝ) (A₀ B X : Set ℂ) : ℝ≥0∞ :=
  liminf (fun n => ENNReal.ofReal
    (eraseCost (planeEntropy ν) (magnify (N n) A₀) (magnify (N n) X) -
      eraseCost (planeEntropy ν) (magnify (N n) B) (magnify (N n) X))) atTop

include hμ hN ha v

/-- The two continuum exteriors are measured against exactly the same
test algebra. No inclusion between the two exteriors is required. -/
theorem transfer_same (hX : IsOpen X) (h₀ : IsOpen A₀) (hA : IsOpen A)
    (hne : A.Nonempty) (hB : IsOpen B) (hb : Bornology.IsBounded B) (hne' : B.Nonempty)
    (hxi : X ⊆ A₀) (hxb : closure X ⊆ B) (h0a : closure A₀ ⊆ A) (h0b : A₀ ⊆ B)
    {z : ℝ} (hz : z < mutualInfo (vacuum globalGerm μ.toMeasure) (D.net X) (D.net A).commutant -
      mutualInfo (vacuum globalGerm μ.toMeasure) (D.net X) (D.net B).commutant) :
    ∀ᶠ n in atTop,
      z < eraseCost (planeEntropy ν) (magnify (N n) A₀) (magnify (N n) X) -
        eraseCost (planeEntropy ν) (magnify (N n) B) (magnify (N n) X) := by
  have hu := hb.subset h0b
  have hx := hu.subset hxi
  have hm := D.local_of_limit (ν := ν) hμ
  have hc := D.circleCover_of_limit (ν := ν) hμ 1
  have hfi : ExteriorFinite (vacuum globalGerm μ.toMeasure) D.net := fun _ _ => finite D hμ
  have hi := (closure_mono hxi).trans h0a
  have hf := finite D hμ hX hx hA hne hi
  have hd : Apart (D.net A).commutant (D.net X) := anti (D.isotone (subset_closure.trans hi))
  by_contra hbad
  apply hz.not_ge
  apply remove_inner v hm (openLimit D hμ) hfi hX hx hB hne' hxb
  intro B₁ h₁ hn h1 h2
  obtain ⟨q,hq⟩ := exists_probe_exhaustion hX
  have ht := hf.tendsto_inner_left v.unit hd.symm (hq.inner hm.isotone hc hX hx _)
  apply le_of_tendsto' (ht.sub_const _)
  intro k
  apply le_of_not_gt
  intro he
  have hu' := hx.subset (hq.subset k)
  have hl := transfer D hμ hN ha (hq.open_set k) hu' hX hx h₀ hu hA hne h₁ hn hB hb
    (hq.inside k) h1 h2 ((hq.inside k).trans hxi) h0a h0b he
  apply hbad
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hl] with n hn' hn''
  exact hn''.trans_le (eraseCost_mono (planeEntropy_submodular ν)
    ((show Window A₀ from ⟨h₀.measurableSet,hu⟩).magnify hn')
    ((show Window B from ⟨hB.measurableSet,hb⟩).magnify hn')
    ((show Window (probeBase (q k)) from ⟨(hq.open_set k).measurableSet,hu'⟩).magnify hn')
    ((show Window X from ⟨hX.measurableSet,hx⟩).magnify hn')
    (image_mono h0b) (image_mono (hq.subset k)) (image_mono hxi))

/-- When the continuum exterior algebras are nested, the full charge
is bounded by the lower limit of the sampled finite deletions. -/
theorem charge_le_liminf (hX : IsOpen X) (h₀ : IsOpen A₀) (hA : IsOpen A)
    (hne : A.Nonempty) (hB : IsOpen B) (hb : Bornology.IsBounded B)
    (hxi : X ⊆ A₀) (h0a : closure A₀ ⊆ A) (hab : A ⊆ B) :
    chargeAt (vacuum globalGerm μ.toMeasure) (D.net B).commutant
      (D.net A).commutant (D.net X) ≤ deletionLimit ν N A₀ B X := by
  have hi := (closure_mono hxi).trans h0a
  have hx := hb.subset (subset_closure.trans (hi.trans hab))
  have hf := finite D hμ hX hx hA hne hi
  have hd : Apart (D.net A).commutant (D.net X) := anti (D.isotone (subset_closure.trans hi))
  rw [hf.charge_inclusion v.unit v.recovery
    ((D.local_of_limit (ν := ν) hμ).matrix X hX hx) (anti (D.isotone hab)) hd]
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  have hn := ne_top_of_lt hz
  have ht := transfer_same D hμ hN ha v hX h₀ hA hne hB hb (hne.mono hab) hxi
    (hi.trans hab) h0a (subset_closure.trans (h0a.trans hab))
    ((ENNReal.lt_ofReal_iff_toReal_lt hn).mp hz)
  refine le_liminf_of_le (h := ?_)
  filter_upwards [ht] with n he
  exact (ENNReal.ofReal_toReal hn).symm.trans_le (ENNReal.ofReal_le_ofReal he.le)

end UniqueCFT.Isolated
end
