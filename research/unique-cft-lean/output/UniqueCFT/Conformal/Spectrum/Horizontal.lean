module

public import UniqueCFT.Conformal.Spectrum.Completion
public import UniqueCFT.Geometry.Pulse.Develop
import Mathlib.Topology.Order.Compact

/-! The horizontal section of the additive completion. A plane net
which is local relative to the input has a canonical lift to the
completion. Approximate disk duality gives equality on all disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Completion

open Geometry.Wedge Geometry.Pulse Entropy.PulseWord.Algebra Set Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set ℂ → VonNeumannAlgebra H} {N : Net H}

structure Generated (P : Set ℂ → VonNeumannAlgebra H) : Prop where
  mono : Monotone P
  generate : ∀ (A : Set ℂ) (T : VonNeumannAlgebra H), IsOpen A →
    (∀ z ∈ A, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ P V ≤ T) → P A ≤ T

def PlaneLocal (N : Net H) (P : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ A U, IsOpen A → IsOpen U → (∀ z ∈ A, ∀ p ∈ U, spacelike (plane z) p) →
    P A ≤ (N.alg U).commutant

def DiskDual (P : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ z : ℂ, ∀ r R : ℝ, 0 < r → r < R → (P (closedBall z r)ᶜ).commutant ≤ P (ball z R)

def horizontal (h : Generated P) : Net H where
  alg S := P (plane ⁻¹' S)
  mono := fun _ _ hs => h.mono (preimage_mono hs)
  generate S T ho ht := by
    apply h.generate _ _ (ho.preimage continuous_plane)
    intro z hz
    obtain ⟨V,hv,hm,he⟩ := ht (plane z) hz
    exact ⟨_,hv.preimage continuous_plane,hm,he⟩

theorem PlaneLocal.relative (hp : PlaneLocal N P) (h : Generated P) :
    Relative N (horizontal h) := by
  intro S U ho hu hs
  exact hp _ _ (ho.preimage continuous_plane) hu (fun z hz => hs (plane z) hz)

theorem PlaneLocal.le (hp : PlaneLocal N P) (h : Generated P)
    {A : Set ℂ} {S : Set Point} (ha : plane '' A ⊆ S) : P A ≤ (net N).alg S :=
  (h.mono (image_subset_iff.mp ha)).trans ((hp.relative h).le S)

theorem PlaneLocal.le_develop (hp : PlaneLocal N P) (h : Generated P) (A : Set ℂ) :
    P A ≤ (net N).alg (develop A) :=
  hp.le h (image_subset_iff.mpr (plane_develop A).ge)

theorem PlaneLocal.develop_le (hp : PlaneLocal N P) (h : Generated P)
    (hl : Local (net N).alg) (hd : DiskDual P) (z : ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) : (net N).alg (develop (ball z r)) ≤ P (ball z R) := by
  have he : Disjoint (closedBall z r)ᶜ (ball z r) :=
    disjoint_compl_left.mono_right ball_subset_closedBall
  have ha := hl _ _ (isOpen_develop isClosed_closedBall.isOpen_compl)
    (isOpen_develop isOpen_ball) (fun _ hx _ hy => spacelike_develop he hx hy)
  exact ha.trans ((anti (hp.le_develop h _)).trans (hd z r R hr hrR))

theorem PlaneLocal.disk (hp : PlaneLocal N P) (h : Generated P) (hl : Local (net N).alg)
    (hd : DiskDual P) (z : ℂ) (R : ℝ) :
    (net N).alg (develop (ball z R)) = P (ball z R) := by
  refine le_antisymm ?_ (hp.le_develop h _)
  apply (net N).generate _ _ (isOpen_develop isOpen_ball)
  intro p hmem
  have hc : IsCompact (shadow p) := isCompact_closedBall _ _
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn ⟨foot p,foot_mem p⟩
    (continuous_id.dist (continuous_const (y := z))).continuousOn
  have ht : dist x z < R := mem_ball.mp (hmem hx)
  obtain ⟨r,hr,hr'⟩ := exists_between ht
  refine ⟨develop (ball z r),isOpen_develop isOpen_ball,?_,
    hp.develop_le h hl hd z (dist_nonneg.trans_lt hr) hr'⟩
  exact fun _ hy => mem_ball.mpr ((hmax hy).trans_lt hr)

end UniqueCFT.GNS.Spectrum.Completion
end
