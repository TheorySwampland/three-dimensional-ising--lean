module

public import UniqueCFT.Conformal.Pressure.ThinOpening
public import UniqueCFT.Conformal.Pressure.Thin

/-!
# Joining finitely many tilted openings

Taking the maximum of two roofs joins their openings. Consequently the
same duality holds for the union, without a connectedness condition.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set Filter
open UniqueCFT.Modular.Inclusion Notch Sweep
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {f g : Profile} {t a b δ : ℝ} {N : Net H}

theorem opening_max (ht : 0 < t) (f g : Profile) :
    opening (t • (fun x => max (f x) (g x))) = opening (t • f) ∪ opening (t • g) := by
  ext z
  simp [opening,lower,mul_max_of_nonneg _ _ ht.le,lt_max_iff,and_or_left]

theorem inTilt_of_roof {D : ℝ} {I : Set ℝ} (ht : 0 < t) (hf : Roof f)
    (hD : ∀ x, f x ≤ D) (hi : ∀ x, 0 < f x → x ∈ I) :
    InTilt N ht D I (thinOpening N ht f) := by
  refine ⟨_,opening_open (roof_scale hf ht),le_rfl,?_⟩
  rintro z ⟨h₁,h₂⟩
  have hz : 0 < z.im := h₁
  have hu : z.im < t * f z.re := h₂
  exact ⟨hi z.re (pos_of_mul_pos_right (hz.trans hu) ht.le),
    hz,hu.trans_le (mul_le_mul_of_nonneg_left (hD _) ht.le)⟩

namespace ThinPlane

variable (p : ThinPlane G)

include p in
theorem opening_max_eq (K : Kinematics G) (ht : 0 < t) (hf : Roof f) (hg : Roof g) :
    thinOpening G.net ht (fun x => max (f x) (g x)) =
      join (thinOpening G.net ht f) (thinOpening G.net ht g) := by
  have ho := opening_open (roof_scale (hf.join hg) ht)
  have hu := opening_open (roof_scale hf ht)
  have hv := opening_open (roof_scale hg ht)
  have he := p.seam Roof.zero ho hu hv (fun _ hz _ => (opening_max ht f g) ▸ hz)
  have hh := le_antisymm he (join_le.mpr
    ⟨p.planar.isotone (by rw [opening_max ht]; exact subset_union_left),
      p.planar.isotone (by rw [opening_max ht]; exact subset_union_right)⟩)
  have hc := congrArg (conjugate (ThinFrame.motion K 0 t)) hh
  rwa [conjugate_join,thin_chart K ht ho,thin_chart K ht hu,thin_chart K ht hv] at hc

include p in
theorem opening_apart (K : Kinematics G) (ht : 0 < t) (hf : Roof f) (hg : Roof g)
    (hd : ∀ x, 0 < f x → 0 < g x → False) :
    Apart (thinOpening G.net ht f) (thinOpening G.net ht g) := by
  have hs : Disjoint (opening (t • f)) (opening (t • g)) := by
    rw [disjoint_left]
    intro z hz hw
    have hp : 0 < z.im := hz.1
    exact hd _ (pos_of_mul_pos_right (hp.trans (show z.im < t*f z.re from hz.2)) ht.le)
      (pos_of_mul_pos_right (hp.trans (show z.im < t*g z.re from hw.2)) ht.le)
  have hu := (p.planar.locality hs).conjugate (ThinFrame.motion K 0 t)
  rwa [thin_chart K ht (opening_open (roof_scale hf ht)),
    thin_chart K ht (opening_open (roof_scale hg ht))] at hu

include p in
theorem pair_dual [TopologicalSpace.SeparableSpace H] (D : CutData K.system)
    (hf : Roof f) (hg : Roof g) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t,
      cap (join (G.net.cut 0).commutant (thinOpening G.net ht f)) (thinOpening G.net ht g) =
        thinAbove G.net ht (fun x => max (f x) (g x)) := by
  filter_upwards [p.dual D (hf.join hg)] with t ht'
  intro ht
  rw [← ht' ht,p.opening_max_eq K ht hf hg,PulseWord.Algebra.cap,PulseWord.Algebra.cap,join_assoc]

end ThinPlane

theorem separated_roofs {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hl : Tendsto r l (𝓝 0)) (hf : Roof f) (hg : Roof g)
    (hab : a ≤ b) (hd : 0 < δ)
    (hc : ∀ x, 0 < f x → x ∈ Icc a b) (he : ∀ x, 0 < g x → x ∈ flanks a b δ) :
    Nonempty (SeparatedTilt N l (fun i => thinOpening N (hr i) f)
      (fun i => thinOpening N (hr i) g)) := by
  obtain ⟨u,hu,hf'⟩ := hf.height
  obtain ⟨v,_,hg'⟩ := hg.height
  exact ⟨a,b,δ,max u v,r,hab,hd,hu.trans_le (le_max_left _ _),hr,hl,
    Eventually.of_forall fun i => inTilt_of_roof (hr i) hf
      (fun x => (hf' x).trans (le_max_left _ _)) hc,
    Eventually.of_forall fun i => inTilt_of_roof (hr i) hg
      (fun x => (hg' x).trans (le_max_right _ _)) he⟩

end UniqueCFT.Entropy.Pulse
end
