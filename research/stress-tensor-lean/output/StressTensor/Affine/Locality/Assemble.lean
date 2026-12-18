module

public import StressTensor.Affine.Locality.Pair
public import StressTensor.Affine.Locality.Screen
public import StressTensor.Affine.Locality.Interface
public import StressTensor.Affine.Locality.Coupling.Joint
import Mathlib.Tactic.Positivity

/-! Single-patch comparison in the original coupled lattice experiment.
The band may enclose either the patch or the changed observations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open Coupling (common lower outer experiment Triple)

variable {ν : CriticalState} {D T : Finset Site} {q q' : Setting D}
    {s m : ℕ} {o p : Site} {α d l N K A C : ℝ} {u : Site → Point 2} {γ : Site → ℝ}

def Match (q q' : Setting D) (T : Finset Site) : Prop :=
  ∀ i : ↥D, i.val ∉ T → q.b i.val = q'.b i.val ∧ (i ∈ q.mask ↔ i ∈ q'.mask)

def Allowed (ν : CriticalState) (s : ℕ) (d : ℝ) (q : Setting D) : Prop :=
  Dose ν s d q.b ∧ ∀ i ∈ D, 0 ≤ q.b i

def JointEstimate (ν : CriticalState) (q q' : Setting D) (u : Site → Point 2)
    (B : Finset ↥D) (L : ℝ) : Prop :=
  let a := common q.b q'.b q.mask q'.mask
  L2Bound (experiment ν a B) (fun z =>
    score ν D q'.b u 0 (select B z.2 (lower a q'.b q'.mask z.1)) -
    score ν D q.b u 0 (select B z.2 (lower a q.b q.mask z.1))) L

theorem Match.field (h : Match q q' T) (B : Finset ↥D) (a : Site → ℝ)
    (x : Space D × Space D) :
    DiffersOn T (outside B q.b) (outside B q'.b) (lower a q.b q.mask x)
      (lower a q'.b q'.mask x) := by
  intro i hi
  obtain ⟨hb, ht⟩ := h i hi
  rw [outside_apply, outside_apply, hb, Coupling.lower_eq a x i hb ht]

def JointTangent (ν : CriticalState) (q q' : Setting D) (u : Site → Point 2) (γ : Site → ℝ)
    (B : Finset ↥D) (L : ℝ) : Prop :=
  let a := common q.b q'.b q.mask q'.mask
  L2Bound (experiment ν a B) (fun z =>
    score ν D q'.b u γ (select B z.2 (lower a q'.b q'.mask z.1)) -
    score ν D q.b u γ (select B z.2 (lower a q.b q.mask z.1))) L

def TangentBound (ν : CriticalState) (q : Setting D) (s : ℕ) (l : ℝ) (o : Site)
    (u : Site → Point 2) (γ : Site → ℝ) (C : ℝ) : Prop :=
  let B := Norm.patch D s l o
  ∀ (ρ : Measure (Space D × Space D)) [IsProbabilityMeasure ρ]
    (U : Space D × Space D → Space D),
    MeasurePreserving U ρ (Norm.outerLaw ν D q.b B q.mask) →
    ∀ w, Collision.Reweight ν D q.b s l o U w →
      Norm.CoefficientBound ρ (fun x ω => Norm.outerPrior ν D q.b B (U x) ω * w x ω)
        (Norm.innerSignal D q.b B) (innerTangent D q.b B u γ) C

theorem joint_tangent (hs : 0 < s) (hl : l ≤ 1) (hm : 2*s ≤ m) (hA : 0 < A)
    (hC : 0 ≤ C) (hscreen : Screening ν s α d l N A) (hmom : Moment ν s d l K)
    (hq : Allowed ν s d q) (hq' : Allowed ν s d q') (ht : Match q q' T)
    (hband : Band o p m T) (hf : Full ν s α D q.b p m)
    (hu : ∀ i : ↥D, i ∉ Norm.patch D s l o → u i.val = 0 ∧ γ i.val = 0)
    (hcoef : TangentBound ν q s l o u γ C) :
    JointTangent ν q q' u γ (Norm.patch D s l o)
      (changeCost K C * (A * ((m:ℝ)/s)^(-N))) := by
  let B := Norm.patch D s l o
  let a := common q.b q'.b q.mask q'.mask
  let ρ := outer ν a B
  let U := lower a q.b q.mask
  let V := lower a q'.b q'.mask
  have ha : Dose ν s d a := Coupling.common_dose hq.1 hq'.1
  have hU : MeasurePreserving U ρ (Norm.outerLaw ν D q.b B q.mask) :=
    Coupling.lower_preserving ν B hq.2 (fun _ => le_max_left _ _)
  have hV : MeasurePreserving V ρ (Norm.outerLaw ν D q'.b B q'.mask) :=
    Coupling.lower_preserving ν B hq'.2 (fun _ => le_max_right _ _)
  let : IsProbabilityMeasure (Norm.outerLaw ν D a B Finset.univ) :=
    Local.probability_report _ _ (prior_nonneg ν D) (prior_total ν D)
  have hW : MeasurePreserving Prod.fst ρ (Norm.outerLaw ν D a B Finset.univ) :=
    measurePreserving_fst
  obtain ⟨h₁, h₂, h₃⟩ := conditional_input (ρ := ρ) ν a B hW.measurable
  have hQ := pull_conditional hW (hmom.direct D a ha o)
  have hP := pull_conditional hV (hmom.inverse D q'.b hq'.1 o q'.mask)
  obtain ⟨r, e, hw, hr, me, he, h8, hc⟩ := hscreen D q.b hq.1 o p m hm hf T hband q.mask
  have hbc (i) (hi : i ∈ B) := (ht i (hband.disjoint hm hs hl hi)).1
  have hm' : 0 < m := by omega
  exact paired_score hU.measurable hV.measurable hu hbc hw hr
    (fun x => hc (outside B q'.b) (U x) (V x) (ht.field B a x))
    (me.comp hU.measurable) (fun x => he (U x)) (by positivity) (pull_moment hU me h8)
    h₁ h₂ h₃ hQ hP hC (hcoef ρ U hU)

theorem joint_estimate (hs : 0 < s) (hl : l ≤ 1) (hm : 2*s ≤ m) (hA : 0 < A)
    (hC : 0 ≤ C) (hscreen : Screening ν s α d l N A) (hmom : Moment ν s d l K)
    (hq : Allowed ν s d q) (hq' : Allowed ν s d q') (ht : Match q q' T)
    (hband : Band o p m T) (hf : Full ν s α D q.b p m)
    (hu : ∀ i : ↥D, i ∉ Norm.patch D s l o → u i.val = 0)
    (hcoef : TangentBound ν q s l o u 0 C) :
    JointEstimate ν q q' u (Norm.patch D s l o)
      (changeCost K C * (A * ((m:ℝ)/s)^(-N))) := by
  exact joint_tangent (γ := 0) hs hl hm hA hC hscreen hmom hq hq' ht hband hf
    (fun i hi => ⟨hu i hi, rfl⟩) hcoef

end StressTensor.Affine.Locality
end
