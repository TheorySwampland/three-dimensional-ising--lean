import UniqueCFT.Lattice.Planar.FlatIntersection

open UniqueCFT UniqueCFT.Geometry UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse

#print axioms UniqueCFT.Geometry.Pulse.Flat.frame_graph
#print axioms UniqueCFT.Geometry.Pulse.Flat.frame_spacelike
#print axioms UniqueCFT.Geometry.Pulse.Flat.covariant
#print axioms UniqueCFT.Geometry.Pulse.Flat.affine_section
#print axioms UniqueCFT.Geometry.Pulse.Flat.frame_curve
#print axioms UniqueCFT.Entropy.Planar.FlatSeam.exists_intersection

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Wedge.System H) (a : Flat) (ha : ‖a.linear‖ < 1) :
    ∃ f : Point ≃ₜ Point, f '' Set.range plane = a.graph ∧
      (∀ p q, spacelike (f p) (f q) ↔ spacelike p q) ∧
      (∃ u : Motion H, ∀ U, IsOpen U → S.net.alg (f '' U) = conjugate u (S.net.alg U)) ∧
      (∀ b : Flat, b ≠ a → ∀ K : Set Point, IsCompact K →
        Narrow.CurveCover ((f ∘ plane) ⁻¹' (a.graph ∩ b.graph ∩ K))) :=
  ⟨a.frame ha, a.frame_graph ha, a.frame_spacelike ha, ⟨a.motion S, a.covariant ha S⟩,
    fun _ hne _ hk => Flat.frame_curve ha hne hk⟩
