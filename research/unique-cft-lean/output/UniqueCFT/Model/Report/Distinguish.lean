module

public import UniqueCFT.Model.Report.Fixed

/-! A limiting block state above a stable observation can encode at
most one magnetic tangent, even if a priori the observation admits
several different limiting block states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Chart

open Filter Set QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A} {i : P.menu.I} {g : Gain P}
    {x y : LawProfile} {G V : Set LawProfile} {r : ℝ} {q : Space P.menu.A}
    (C : Chart P n w a i g V)

theorem fiber_endpoint (hq : q ∈ C.fiber x) :
    ∃ j l : ℕ → ℕ, AtEndpoint C.grid (magneticOrbit ν p) univ x j l ∧
      Tendsto (fun k => C.point (j k+l k)) atTop (𝓝 q) := by
  obtain ⟨k,hk,hy,h⟩ := hq
  let j := fun m => k m / 2
  let l := fun m => k m - j m
  have he (m) : j m + l m = k m := by unfold l j; omega
  have hj : Tendsto j atTop atTop :=
    tendsto_atTop.mpr fun d => (hk.eventually_ge_atTop (2*d)).mono fun m hm => by
      unfold j
      omega
  have hl : Tendsto l atTop atTop :=
    tendsto_atTop.mpr fun d => (hk.eventually_ge_atTop (2*d)).mono fun m hm => by
      unfold l j
      omega
  refine ⟨j,l,⟨(C.grid.time_atTop C.shift).comp hj,hl,.of_forall fun _ _ _ => trivial,
    hy.congr fun m => ?_⟩,h.congr fun m => ?_⟩
  · rw [C.shift,he]
    rfl
  · rw [he]
    rfl

theorem distinguish (hr : r < 1/2) (hp : tsupport ⇑p.test ⊆ Metric.closedBall 0 r)
    (hs : StableOn (magneticOrbit ν p) G) (hc : G ⊆ clusterSet (magneticOrbit ν p))
    (hx : x ∈ G) (hy : y ∈ G) (h₁ : q ∈ C.fiber x) (h₂ : q ∈ C.fiber y) : x = y := by
  by_contra hne
  obtain ⟨f,F,ε,hf,hF,he,hsep⟩ := separating_cosine hs hc hp hx hy hne
  obtain ⟨m,hu,ha⟩ := ((C.orbit.readout C.ratio hr hp
    (by norm_num : (1:ℝ)/4 < 1/2) hf hF (half_pos he)).and
      (C.orbit.entry_approximation hr hp)).exists
  obtain ⟨S,z,hz,K,hK,hl⟩ := ha f _ (half_pos he) (fun _ => a)
  have hdist (j k : ℕ) : dist (z j) (z k) ≤ K * (2 * (w.cost * dist (C.point j) (C.point k))) :=
    (hl j k).trans (mul_le_mul_of_nonneg_left
      ((Allowed.entry_lipschitz _ _ S a).trans (mul_le_mul_of_nonneg_left
        (C.rooted_distance S j k) zero_le_two)) hK)
  have hread := (hu univ).close (z' := fun j k => z (j+k)) (fun _ _ => hz _)
  rw [add_halves] at hread
  obtain ⟨j,l,hj,hj'⟩ := C.fiber_endpoint h₁
  obtain ⟨k,t,hk,hk'⟩ := C.fiber_endpoint h₂
  apply hread.separates hs hx hy hF.1.continuousAt hF.1.continuousAt hsep hj hk
  have hlimit := (((hj'.dist hk').const_mul w.cost).const_mul 2).const_mul K
  rw [dist_self,mul_zero,mul_zero,mul_zero] at hlimit
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => hdist _ _) hlimit

end UniqueCFT.Report.Radial.Chart
end
