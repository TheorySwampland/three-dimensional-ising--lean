module

public import UniqueCFT.Model.Report.Spatial.Reflection
public import UniqueCFT.Lattice.Report.Spatial.Relabel
public import UniqueCFT.Lattice.Report.Profile.Relabel

/-! The lattice permutations in the finite-ring table give the same
mirror action on the limiting coefficient. For spin reversal the
underlying spatial motion is the identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial

open QFTInfra.Foundation QFTModel.Ising3D Arc Null
open Rigidity.Profile (site Scheme radial coupling kernel)
open _root_.UniqueCFT.Radial (mirror mirror_twice mirror_zero)
open scoped TensorProduct

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] {b : ℕ}

theorem Motion.site_point (g : Motion) (b n : ℕ) (z : Site) :
    g.rigid.motion (Rigidity.Profile.site b n z) = Rigidity.Profile.site b n (g.site z) := by
  have h (i : Site) : Rigidity.Profile.site b n i = latticePoint ((b:ℝ)^n)⁻¹ i := by
    funext k
    simp only [Rigidity.Profile.site,latticePoint,div_eq_inv_mul]
  rw [h,h,g.point]

theorem Motion.site_mirror (g : Motion) {y : Point 2} (h : g.rigid = mirror y)
    (b n : ℕ) (z : Site) :
    (mirror y).motion (Rigidity.Profile.site b n z) = Rigidity.Profile.site b n (g.site.symm z) := by
  have ht := g.site_point b n (g.site.symm z)
  rw [h,Equiv.apply_symm_apply] at ht
  rw [← ht,mirror_twice]

variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {L : Local B Y →ₗ[B] Mark B H} {D : Mark B H →ₗ[ℝ] Z}
    {J : V →ₗ[ℝ] Local B Y} {U : W →ₗ[ℝ] Local B Y}
    {A : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {F : Z ≃L[ℝ] Z}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

theorem mirror_kernel {G : Type} [Group G] [Fintype G] {Q : Action G}
    (h : Scheme b (Rigidity.Profile.radial (Fin 3)) (coupling A E F) (Profile.table L D J U))
    (φ : G →* Equiv.Perm Y) (g : G) {y : Point 2} (hy : (Q.motion g).rigid = mirror y)
    (T : Z →L[ℝ] Z) (hF : ∀ z, T (F z) = F (T z))
    (hL : ∀ f, D (L ((Q.reading φ g).baseChange B f)) = T (D (L f)))
    (hJ : ∀ v, (Q.reading φ g).baseChange B (J v) = J v)
    (hU : ∀ w, (Q.reading φ g).baseChange B (U w) = U w)
    (v : V) (w : W) (x : Point 2) (hx : x ≠ 0) :
    T (Rigidity.Profile.kernel b (coupling A E F) (Profile.table L D J U) x v w) =
      Rigidity.Profile.kernel b (coupling A E F) (Profile.table L D J U) ((mirror y).motion x) v w := by
  have hn (z : Point 2) (hz : z ≠ 0) : (mirror y).motion z ≠ 0 :=
    fun he => hz ((mirror y).motion.injective (he.trans (mirror_zero y).symm))
  exact (Profile.relabel_kernel h (Q.relabel φ g) (mirror y).motion T
    ((Q.motion g).site_mirror hy b) (mirror y).motion.continuous hn hF hL hJ hU hx v w).symm

theorem spin_kernel (h : Scheme b (Rigidity.Profile.radial (Fin 3)) (coupling A E F) (Profile.table L D J U))
    {φ : Y → Y} (hφ : Function.Involutive φ)
    (T : Z →L[ℝ] Z) (hF : ∀ z, T (F z) = F (T z))
    (hL : ∀ f, D (L ((tableSpin φ).baseChange B f)) = T (D (L f)))
    (hJ : ∀ v, (tableSpin φ).baseChange B (J v) = J v)
    (hU : ∀ w, (tableSpin φ).baseChange B (U w) = U w)
    (v : V) (w : W) (x : Point 2) (hx : x ≠ 0) :
    T (Rigidity.Profile.kernel b (coupling A E F) (Profile.table L D J U) x v w) =
      Rigidity.Profile.kernel b (coupling A E F) (Profile.table L D J U) x v w :=
  (Profile.relabel_kernel h (Relabel.spin φ hφ) id T (fun _ _ => rfl) continuous_id
    (fun _ hz => hz) hF hL hJ hU hx v w).symm

end UniqueCFT.Report.Spatial
end
