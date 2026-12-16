module

public import UniqueCFT.Model.AngularReserve
public import UniqueCFT.Model.AngularFixed
public import UniqueCFT.Lattice.Loop.Choose
public import UniqueCFT.Lattice.Loop.ForceIdentity
public import UniqueCFT.Lattice.Loop.Experiment
import Mathlib.Tactic.Linarith

/-!
# One angular profile for the original plane

The two label intervals contain 0 and log 3. The power is small
enough for the common-arc estimate, the speed pays for both variations
and the final aperture is chosen after the polygon bound. All cutoffs
are constants independent of the lattice spacing.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set MeasureTheory Filter Real Selection Selection.FiniteArm Selection.Loop
open Entropy.Sweep QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {α E E₁ E₂ E₃ c D K A H : ℝ}

/-- The constants and lattice estimates needed for the last
stationary comparison, before choosing the testing label. -/
structure AngularParameter (ν : CriticalState) (P : AngularProfile) where
  first : P.a < 0
  last : log 3 < P.b
  time : P.α ≤ 1/8
  law : P.U = physicalAngle ν
  density : P.ρ = powerDensity P.p
  force : ∃ F, ForceControl (planeForce ν) P.η F
  balance : Shoulder.Balance (planeEntropy ν) P.η
  identity : RadiusIdentity ν P
  C : ℝ
  reserve : Reserve P.p C P.η
  budget : FilletBudget ν P C
  far : FarArmBound ν P.α (2*P.η) budget.c budget.D budget.K budget.A
  B : ℝ
  bound : 0 < B
  mean : PolygonMean ν P.α P.p (1/4) B
  loss : ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ PolygonLoss ν P.α P.p C P.η δ L
  error : errorCost P budget.X budget.A * P.η ^ (1/32 : ℝ) *
    Selection.FiniteArm.envelopeCost P.α P.a P.b B ≤ π

theorem exists_angular_parameter (hα : 0 < α) (ha : α ≤ 1/8)
    (hE : 0 < E) (hc : 0 < c) (hc' : c ≤ 1) (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (h : FarArmBound ν α E c D K A) (hf : ForceControl (planeForce ν) E₁ H)
    (hg : Shoulder.Balance (planeEntropy ν) E₂) (he : 0 < E₃) (hv : FilletVariation ν E₃) :
    ∃ P : AngularProfile, Nonempty (AngularParameter ν P) := by
  obtain ⟨p,C,η,B,δ,L,hr,hp,hC,hB,hδ,hL,hm,hl⟩ := h.choose_polygon hα ha hE hc hc' hD hK hA
  have hl₀ : 0 < log 3 := log_pos (by norm_num)
  have hab : (-1:ℝ) < log 3 + 1 := by linarith only [hl₀]
  let P₀ := planePowerProfile ν hf hab hα zero_lt_one hr.power
  obtain ⟨v,d,hv₀,hd,hw,hcap⟩ := small_speed P₀ c K
  let P₁ := planePowerProfile ν hf hab hα hv₀ hr.power
  obtain ⟨X,hX⟩ := plane_smoothed_pair_bound ν hα
  have hu := lt_min (half_pos hE) (lt_min hf.positive (lt_min hg.positive (lt_min he hr.width)))
  obtain ⟨ε,hε,hε',hs,hsmall⟩ := small_aperture hr.power hu (errorCost P₁ X A)
    (Selection.FiniteArm.envelopeCost P₁.α P₁.a P₁.b B)
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := (show ε ≤ E/2 ∧ ε ≤ E₁ ∧ ε ≤ E₂ ∧ ε ≤ E₃ ∧ ε ≤ η by
    simpa only [le_min_iff] using hε')
  have hf' := force_restrict hf hε h₁
  have hg' := balance_restrict hg hε h₂
  have hv' : FilletVariation ν ε := fun β hβ => hv β ⟨hβ.1,hβ.2.trans h₃⟩
  let P := planePowerProfile ν hf' hab hα hv₀ hr.power
  have hr' : Reserve p C ε := ⟨hr.power,hr.constant,hε,h₄.trans_lt hr.small,
    (reserve_mono p hr.constant hε h₄).trans hr.half⟩
  let x : FilletBudget ν P C :=
    ⟨c,D,K,A,X,d,hc,hc',hD,hK,hA,hX,hp,hs,hC,hd,hw,hcap⟩
  have hid : RadiusIdentity ν P :=
    hv'.identity hf' hg' hr'.small.le (hp.trans_lt (by norm_num)) rfl rfl
  have hfar : FarArmBound ν α (2*ε) c D K A :=
    fun β hβ => h β ⟨hβ.1,hβ.2.trans (by linarith only [h₀])⟩
  have hl' : PolygonLoss ν α p C ε δ L :=
    fun u u' => hl u ⟨u'.1,u'.2.trans h₄⟩
  exact ⟨P,⟨⟨neg_one_lt_zero,lt_add_one _,ha,rfl,rfl,⟨_,hf'⟩,hg',hid,C,hr',x,hfar,
    B,hB,hm,⟨δ,L,hδ,hL,hl'⟩,hsmall⟩⟩⟩

end UniqueCFT
end
