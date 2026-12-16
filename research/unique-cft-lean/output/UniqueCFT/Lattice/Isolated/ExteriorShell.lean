module

public import UniqueCFT.Lattice.Isolated.ExteriorOdds
public import UniqueCFT.Lattice.Record.Product
public import UniqueCFT.Lattice.PlaneConvergence
public import UniqueCFT.Entropy.Mutual.Plane
import UniqueCFT.Entropy.PlaneRestriction
import UniqueCFT.Lattice.PlanePinBridge
import Mathlib.Tactic.Linarith

/-!
# Vanishing information across a sufficiently large ratio of radii

The two shells and the two endpoints use four distinct geometric
levels. Controlling the shells against each endpoint costs two copies
of the prescribed error. Controlling the pair of retained labels costs
one more. The farther endpoint can fill the whole remaining cube.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Record Entropy Entropy.Mutual Filter
open QFTModel.Ising3D (CriticalState)

variable {n : ℕ} {δ ε : ℝ} {P Q K : Finset PlaneSite}

namespace GeometricHeight

variable (G : GeometricHeight)

theorem shell_bound (h : SmallOdds G.ratio δ) (n : ℕ) :
    BackgroundBound (G.layers n).shells (G.layers n).layout.ends (Real.exp (δ+δ)) := by
  have h₁ := G.odds (S := planeBlock (G.layers n).layout.left_sub)
    (T := (G.layers n).shells) h 2 (fun _ hi => G.near hi) (fun _ hi => (G.shells hi).1)
  have h₂ := G.odds (S := (G.layers n).shells)
    (T := planeBlock (G.layers n).layout.right_sub) h 12
    (fun _ hi => (G.shells hi).2) (fun _ hi => G.far hi)
  refine odds_reverse (odds_union h₁ (odds_reverse h₂) ?_)
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hn := G.shells hj
  rcases Finset.mem_union.mp hi with ht | ht
  · have hv := G.near ht
    omega
  have hv := G.far ht
  omega

theorem label_bound (h : SmallOdds G.ratio δ) (n : ℕ) :
    BackgroundBound ((G.layers n).left.support (G.layers n).layout)
      ((G.layers n).right.support (G.layers n).layout.swap) (Real.exp δ) :=
  G.odds h 6 (fun _ hi => G.left hi)
    (fun _ hi => (by decide : 7 < 10).trans_le (G.right hi))

theorem product_bound (h : SmallOdds G.ratio δ) (hp : P ⊆ planeBox n) (hq : Q ⊆ planeBox n)
    (hP : ∀ i ∈ P, latticeRadius (planeEmbed i - planeEmbed G.center) ≤ G.base)
    (hQ : ∀ i ∈ Q, G.radius 13 < latticeRadius (planeEmbed i - planeEmbed G.center))
    (hd : Disjoint P Q) :
    ProductBound (finiteJoint (planeBoxLaw n) (planeBox n) hd) (Real.exp (δ+δ+δ)) := by
  let Z := G.layers n
  have h₁ : P ⊆ Z.inner := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨by simpa [Z] using hp hi,?_⟩
    apply (G.height_iff _ 2).mpr
    have hm : G.radius 0 ≤ G.radius 2 := G.strict.monotone (by decide)
    exact (hP i hi).trans (by simpa [radius] using hm)
  have h₂ : Q ⊆ Z.outer := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨by simpa [Z] using hq hi,?_⟩
    exact Nat.lt_of_not_ge fun he => (hQ i hi).not_ge ((G.height_iff _ 13).mp he)
  have he := Z.layout.productBound (fun _ => false) Z.shells_sub Z.leftCut Z.rightCut
    (G.shell_bound h n) (G.label_bound h n)
  have hv := ProductBound.finiteJoint_mono h₁ h₂ (Finset.union_subset Z.layout.left Z.layout.right) he
  rwa [planePinnedLaw_eq,pinned_empty,Finset.sdiff_empty,← Real.exp_add] at hv

theorem finite_bound (h : SmallOdds G.ratio δ) (hp : P ⊆ planeBox n) (hq : Q ⊆ planeBox n)
    (hP : ∀ i ∈ P, latticeRadius (planeEmbed i - planeEmbed G.center) ≤ G.base)
    (hQ : ∀ i ∈ Q, G.radius 13 < latticeRadius (planeEmbed i - planeEmbed G.center))
    (hd : Disjoint P Q) :
    cmi (finiteEntropy (planeBoxLaw n) (planeBox n)) P ∅ Q ≤ δ+δ+δ := by
  have h₁ := cmi_finiteEntropy_le_log _ _ hd (Finset.union_subset hp hq)
    (G.product_bound h hp hq hP hQ hd)
  rwa [Real.log_exp] at h₁

end GeometricHeight

theorem exterior_ratio (ν : CriticalState) (hε : 0 < ε) :
    ∃ d : ℕ, ∀ (o : PlaneSite) (r : ℕ), 0 < r →
      ∀ {P K : Finset PlaneSite}, P ⊆ K →
      (∀ i ∈ P, latticeRadius (planeEmbed i - planeEmbed o) ≤ r) →
      (∀ j ∉ K, d*r < latticeRadius (planeEmbed j - planeEmbed o)) →
      planeEntropy ν P + planeEntropy ν K - planeEntropy ν (K \ P) ≤ ε := by
  obtain ⟨d,hd,h⟩ := exists_small_odds ν (show 0 < ε/3 by linarith)
  refine ⟨d^13,fun o r hr P K hi hP hQ => planeEntropy_exterior_le ν hi ?_⟩
  let G : GeometricHeight := ⟨o,r,d,hr,hd⟩
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop P)] with n hn
  exact (G.finite_bound h hn Finset.sdiff_subset hP
    (fun i hi => hQ i (Finset.mem_sdiff.mp hi).2)
    (disjoint_sdiff_self_right.mono_left hi)).trans (by linarith)

end UniqueCFT.Isolated
end
