module

public import UniqueCFT.Entropy.Pulse.Variation.Family
public import UniqueCFT.Entropy.Pulse.CappedNet
public import UniqueCFT.Conformal.Pressure.AlignLower

/-! A local price at the target shape. Both the opposite rail
and the external arms stay fixed during a one-sided alteration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Pressure
open UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {R h τ k L : ℝ} {u : Frames G.net G.vacuum h τ k}

def feeFrame (K : Kinematics G) (v : Vacuum G.vacuum)
    (V : RailMotion G.net G.vacuum R) (i : Bool) : FeeFrame G.vacuum :=
  if i then FeeFrame.identity G.vacuum else FeeFrame.lower K V v.unit (2*R)

def feeProfile (a : Rails (2*R) L) (i : Bool) : Profile :=
  if i then a.g else -a.k

def SidePrices (K : Kinematics G) (v : Vacuum G.vacuum) (c : DiskSeam u R)
    (V : RailMotion G.net G.vacuum R) (s : Speed R h τ k) : Prop :=
  ∀ {l p r : Path} {f : Shape} {a : Rails (2*R) (duration h (l++p++r))},
    Path.Straight (l++p++r) → Outward s p f → a.Guarded → Placed s l p r f a →
    ∀ i : Bool, ∀ I : Set ℝ, IsCompact I →
      I ⊆ Ioo (offset R h τ k l i) (offset R h τ k (l++p) i) →
      ∃ B, 0 ≤ B ∧ PatchDensity G ((feeFrame K v V i).map
        (join (Capped.fixed G.net a i) (c.station V l p r).both)) (feeProfile a i) I B

theorem feeFrame_cut (K : Kinematics G) (v : Vacuum G.vacuum)
    (V : RailMotion G.net G.vacuum R) (C : CutData K.system)
    (a : Rails (2*R) L) (i : Bool) :
    (feeFrame K v V i).map (Capped.moving G.net a i) = oppositeCut G.net (feeProfile a i) := by
  cases i
  · exact FeeFrame.lower_cut C V v.unit a
  · rfl

theorem feeProfile_continuous (a : Rails (2*R) L) (i : Bool) : Continuous (feeProfile a i) := by
  cases i
  · exact a.k_cont.neg
  · exact a.g_cont

theorem feeProfile_bounded (a : Rails (2*R) L) (i : Bool) : ∃ M : ℝ, ∀ x, |feeProfile a i x| ≤ M := by
  cases i
  · obtain ⟨M,hM⟩ := a.bounded_k
    refine ⟨M,fun x => ?_⟩
    change |-a.k x| ≤ M
    rw [abs_neg]
    exact hM x
  · exact a.bounded_g

end UniqueCFT.Entropy.Pulse.Variation
end
