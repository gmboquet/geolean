language "1.0";
module coupling.moving_box_study version "1";
import scicert.packages.dynamics version "1.0" as dyn;
let result = "Original finite law over the moving-box endpoint enclosures";
inference selected {
    definition = dyn.moving_box_ensemble(
        request_digest = "sha256:2dc72c53f71c1aabb88eb4780cc1cdf405720a94c4703fd535776874c93b4cd2",
        packet_digest = "sha256:013802914d2364988669ce6b88ee5d895e7fe6b8b500d58ac35ca61d6cf93b26",
        sampling_request_digest = "sha256:29c6d1174d740996018941c77aa792f806517d8903d3213927a77a872689bac6"
    );
}
