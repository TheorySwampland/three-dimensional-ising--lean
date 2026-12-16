module

public import UniqueCFT.Model.Report.History

/-! A finite comparison of the measured reports with a common suffix
removes all choices of the limiting code. No contraction is required
for the map on rooted log-ratio states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter Set QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {n : ℕ}
    {w : Weight} {a : P.menu.A} {i : P.menu.I}
    {x : LawProfile} {G V : Set LawProfile}

def Forgets (P : Protocol ν p) (n : ℕ) (w : Weight) (a : P.menu.A) : Prop :=
  ∀ ε > (0:ℝ), ∃ k : ℕ, ∀ (s : ℕ) (O O' : Orbit P s n), O.Measured → O'.Measured →
    (∀ j < k, (O.state (j+1)).slot = (O'.state (j+1)).slot) →
      dist ((O.state k).radial w a) ((O'.state k).radial w a) ≤ ε

variable (C : Chart P n w a i (fun _ W => W.secondGain n) V)

theorem Chart.restarts_of_forgets (M : P.Measured n) (hm : Forgets P n w a)
    (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hc : x ∈ clusterSet (magneticOrbit ν p)) : C.Restarts x := by
  obtain ⟨R⟩ := C.history M.ready M.close
  intro ε he
  obtain ⟨k,hk⟩ := hm _ (half_pos he)
  obtain ⟨q,_,hq⟩ := R.finite_limit hs hx hv hc k
  refine ⟨k,q,?_⟩
  intro j hj hy
  filter_upwards [(eventually_all_finset (Finset.range k)).mpr
    (fun t _ => R.fixed_slot hs hx hv hj hy t),
    Metric.tendsto_nhds.mp (hq j hj hy) _ (half_pos he)] with l hl hq'
  have hd := hk _ (C.orbit.suffix (j l)) (R.path (j l))
    (C.orbit.suffix_measured (j l) C.follows) (R.policy (j l)) (fun t ht => by
      obtain ⟨h₁,h₂⟩ := hl t (Finset.mem_range.mpr ht)
      exact h₁.trans h₂.symm)
  rw [Orbit.suffix_radial] at hd
  exact (dist_triangle _ (R.value k (j l)) _).trans
    ((add_le_add hd hq'.le).trans_eq (add_halves ε))

theorem Chart.measured_fixed (M : P.Measured n) (hm : Forgets P n w a)
    (hs : StableOn (magneticOrbit ν p) G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hc : x ∈ clusterSet (magneticOrbit ν p)) :
    ∃ q ∈ C.block.domain, C.fiber x = {q} ∧ C.block.step q = q :=
  C.fixed_state hs hx hv hc (C.restarts_of_forgets M hm hs hx hv hc)

end UniqueCFT.Report.Radial
end
