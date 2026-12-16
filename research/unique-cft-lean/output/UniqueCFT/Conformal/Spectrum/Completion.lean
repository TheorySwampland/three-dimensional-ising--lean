module

public import UniqueCFT.Geometry.Wedge.Net
public import UniqueCFT.Entropy.Planar.Net

/-!
# Additive completion of a local net

Take the largest locally generated net relatively local to a fixed net.
The universal property uses only open sets. Dual pairs of open regions
are unchanged. When such pairs separate spacelike points the completed
net is itself local.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Completion

open Geometry.Wedge Entropy.Planar Entropy.PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Relative (N Q : Net H) : Prop :=
  ∀ S U, IsOpen S → IsOpen U → (∀ p ∈ S, ∀ q ∈ U, spacelike p q) →
    Q.alg S ≤ (N.alg U).commutant

def readings (N : Net H) (S : Set Point) : Operators H :=
  {x | ∃ Q, Relative N Q ∧ x ∈ Q.alg S}

def hull (N : Net H) (S : Set Point) : VonNeumannAlgebra H :=
  (dual (readings N S)).commutant

variable {N Q : Net H} {S U : Set Point} {B : VonNeumannAlgebra H}

theorem Relative.le (h : Relative N Q) (S : Set Point) : Q.alg S ≤ hull N S := by
  intro x hx
  exact mem_algebra (S := fun _ => readings N S) (A := ∅) ⟨Q,h,hx⟩

theorem hull_le :
    hull N S ≤ B ↔ ∀ Q, Relative N Q → Q.alg S ≤ B := by
  refine ⟨fun h Q hq => (hq.le S).trans h, fun h => ?_⟩
  apply algebra_le (S := fun _ => readings N S) (A := ∅) |>.mpr
  rintro x ⟨Q,hq,hx⟩
  exact h Q hq hx

def net (N : Net H) : Net H where
  alg := hull N
  mono := fun S U h => hull_le.mpr (fun Q hq => (Q.mono h).trans (hq.le U))
  generate S B ho ht := by
    apply hull_le.mpr
    intro Q hq
    apply Q.generate _ _ ho
    intro p hp
    obtain ⟨T,ho',hm,hle⟩ := ht p hp
    exact ⟨T,ho',hm,(hq.le T).trans hle⟩

theorem net_le : (net N).alg S ≤ B ↔ ∀ Q, Relative N Q → Q.alg S ≤ B := hull_le

theorem net_relative (N : Net H) : Relative N (net N) :=
  fun S U ho hu hs => net_le.mpr (fun _ hq => hq S U ho hu hs)

theorem spacelike_swap {p q : Point} (h : spacelike p q) : spacelike q p := by
  unfold spacelike at *
  linarith

theorem le_net (h : Local N.alg) (S : Set Point) : N.alg S ≤ (net N).alg S := by
  have hr : Relative N N := fun W V hw hv hs =>
    h V W hv hw (fun x hx y hy => spacelike_swap (hs y hy x hx))
  exact hr.le S

theorem eq_of_duality (h : Local N.alg) (ho : IsOpen S) (hu : IsOpen U)
    (hs : ∀ p ∈ S, ∀ q ∈ U, spacelike p q) (he : (N.alg U).commutant = N.alg S) :
    (net N).alg S = N.alg S :=
  le_antisymm ((net_relative N S U ho hu hs).trans_eq he) (le_net h S)

end UniqueCFT.GNS.Spectrum.Completion
end
