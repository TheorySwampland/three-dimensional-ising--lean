module

public import UniqueCFT.Entropy.WordVacuum
public import UniqueCFT.Entropy.WordJoint

/-!
# Joining spatial tests

The reserve of a single interior approximation stays available when
another commuting algebra is adjoined. The only new cyclicity needed is
that of the common exterior.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter TopologicalSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {Ω : H} {X Y : VonNeumannAlgebra H}

theorem Matrices.parallel [Nontrivial H] {S T : ℕ → VonNeumannAlgebra H}
    (hs : Matrices atTop S X) (ht : Matrices atTop T Y) (hxy : Apart X Y) :
    Matrices atTop (fun n => join (S n) (T n)) (join X Y) := by
  have hd : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    exact (eventually_ge_atTop (max a.1 a.2)).mono fun _ h =>
      ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  have hm := (hs.product ht hxy).comp hd
  dsimp only [Function.comp_def] at hm
  exact hm

theorem Interior.extend (p : Interior Ω X) (hΩ : ‖Ω‖ = 1) (hy : Approximable Y)
    (hxy : Apart X Y) (he : Cyclic (join X Y).commutant Ω) :
    Nonempty (Interior Ω (join X Y)) := by
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  obtain ⟨S, hs⟩ := hy
  refine ⟨⟨fun n => join (p.seq n) (S n), p.matrix.parallel hs hxy, he, ?_⟩⟩
  intro n
  obtain ⟨L,hl,ha,hc⟩ := p.reserve n
  exact ⟨L, hl.trans (le_join_left _ _), ha.join_right (hxy.mono hl (hs.subset n)), hc⟩

theorem spatial_test_join (hΩ : ‖Ω‖ = 1) (hx : (spatialGain Ω).test X)
    (hy : (spatialGain Ω).test Y) (hxy : Apart X Y) (he : Cyclic (join X Y).commutant Ω) :
    (spatialGain Ω).test (join X Y) := by
  have hy' := spatial_approximable hy
  change Factor X ∨ Nonempty (Interior Ω X) at hx
  rcases hx with hf | hp
  · change Factor Y ∨ Nonempty (Interior Ω Y) at hy
    rcases hy with hg | hq
    · have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
      exact Or.inl (hf.join_factor hg hxy)
    · obtain ⟨q⟩ := hq
      rw [join_comm] at he ⊢
      exact Or.inr (q.extend hΩ hf.approximable hxy.symm he)
  · obtain ⟨p⟩ := hp
    exact Or.inr (p.extend hΩ hy' hxy he)

end UniqueCFT.Entropy.PulseWord.Algebra
end
