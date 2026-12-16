module

public import UniqueCFT.Conformal.Diamond.Future
public import UniqueCFT.Conformal.Domain.Fits

/-! The three-variable thermal tube at physical length h. The
real localization boxes are measured in multiples of h, before
any dilation operator on the reconstructed field is known. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open QFTInfra.Foundation QFTInfra.WightmanAxiom GNS.Spectrum
open Geometry.Wedge (conjugate)
open Filter Set
open scoped Topology

namespace Axes

variable (R : WightmanFamily 2) {h : ℝ}

theorem scaled_sum (h : ℝ) :
    h • first + h • second + h • third = h • time := by
  rw [← smul_add,← smul_add,axes_sum,one_smul]

def scaledTube (hh : 0 < h) : Tube (timeHeat R) h :=
  tube R _ _ _ (Future.closed_smul first_future hh.le) (Future.closed_smul second_future hh.le)
    (Future.closed_smul third_future hh.le) time time_future hh.le (scaled_sum h)

theorem scaled_orbit (hh : 0 < h) (x : GNS.space R) (z a b c : ℝ) :
    (scaledTube R hh).orbit x z a b c =
      GNS.translation R (h • point (a+z) (b+z) (c+z)) x := by
  rw [scaledTube,tube_orbit_real,← point_add,point_diag,smul_add]
  unfold point
  rw [smul_add,smul_add,smul_comm a h,smul_comm b h,smul_comm c h]
  simp only [add_assoc,smul_smul]

end Axes

variable {R : WightmanFamily 2} {N M : ℝ → VonNeumannAlgebra (GNS.space R)}

/-- A fixed open box of relative displacements working at all
sufficiently small physical lengths. -/
def ScaledFits (M N : ℝ → VonNeumannAlgebra (GNS.space R)) : Prop :=
  ∃ a : Point 2, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ y : Point 2, ‖y-a‖ < δ → conjugate (GNS.translationUnitary R (h • y)) (M h) ≤ N h

namespace ScaledFits

private theorem interval {p z δ d L : ℝ} (hδ : 0 < δ) (hd : d ≤ δ) (hz : |z| ≤ 1)
    (hL : |p| + δ + 2 ≤ L) :
    ∃ J : Interval d L, ∀ t ∈ Ioo J.left J.right, |t+z-p| < δ := by
  have hi := abs_sub p z
  have hl := abs_sub (p-z) δ
  have hr := abs_add_le (p-z) δ
  rw [abs_of_pos hδ] at hl hr
  refine ⟨⟨p-z-δ,p-z+δ,by linarith,by linarith,by linarith⟩,?_⟩
  intro t ht
  change p-z-δ < t ∧ t < p-z+δ at ht
  rw [abs_lt]
  constructor <;> linarith [ht.1,ht.2]

theorem edge (h : ScaledFits M N) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ hu : 0 < u,
      ∀ d K : ℝ, d ≤ δ → L ≤ K → ∀ A ∈ M u, ∀ z : ℝ, |z| ≤ 1 →
        EdgeBox (Modular.vacuumPairs (N u) (GNS.vacuum R))
          ((Axes.scaledTube R hu).orbit (A (GNS.vacuum R)) z)
          ((Axes.scaledTube R hu).orbit (star A (GNS.vacuum R)) z) d K := by
  obtain ⟨x,r,hr,hx⟩ := h
  obtain ⟨a,b,c,δ,hδ,hbox⟩ := Axes.box
    (show ∀ᶠ y in 𝓝 x, ‖y-x‖ < r from by
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      rwa [Metric.mem_ball,dist_eq_norm] at hy)
  refine ⟨δ,|a| + |b| + |c| + δ + 2,hδ,by positivity,?_⟩
  filter_upwards [hx] with u hu'
  intro hu d K hd hK A hA z hz
  obtain ⟨J,hJ⟩ := interval (p := a) (L := K) hδ hd hz (by linarith [abs_nonneg b,abs_nonneg c])
  obtain ⟨Q,hQ⟩ := interval (p := b) (L := K) hδ hd hz (by linarith [abs_nonneg a,abs_nonneg c])
  obtain ⟨I,hI⟩ := interval (p := c) (L := K) hδ hd hz (by linarith [abs_nonneg a,abs_nonneg b])
  refine ⟨J,Q,I,?_⟩
  intro r hr s hs t ht
  rw [Axes.scaled_orbit,Axes.scaled_orbit]
  exact Fits.pair _ (hu' _ (hbox _ _ _ (hJ r hr) (hQ s hs) (hI t ht))) hA

end ScaledFits
end UniqueCFT.Diamond.Domain
end
