-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation

open D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalCompletenessRefutation
open D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation

/-- Transfer the fixed upstream refutation to the existing publication's target. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  refine D5.S3.Combinatorics.Graph.Chromatic.GerlingMultiorbitalOrbitalRefutation.result ?_
  intro G _ _ n m A B hA hB hF
  let first : GerlingConverseTarget.GraphAction G n :=
    ⟨A.edges, A.ordered, A.action, A.preserves⟩
  let second : GerlingConverseTarget.GraphAction G m :=
    ⟨B.edges, B.ordered, B.action, B.preserves⟩
  have hF' : GerlingConverseTarget.multiorbital first =
      GerlingConverseTarget.multiorbital second := by
    change multiorbital A = multiorbital B
    exact hF
  have hOP := h G n m first second hA hB hF'
  change orbital A = orbital B at hOP
  exact hOP
