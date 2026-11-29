language "1.0";
module coupling.moving_stock version "1";
import scicert.packages.dynamics version "1.0" as dyn;
let result = "Conservative closure on the original moving exchange schedule";
inference selected {
    definition = dyn.moving_box_history(
        request_digest = "sha256:e13114c5006189b5db08a92294383646f3d6333a0fe8c620f644bdf5f94fe041",
        packet_digest = "sha256:6e372191952ce1c7391058e0d985c813eb3c0fbc53f959051f88628d027e136f",
        geometry_request_digest = "sha256:b6cacc122b26a91653a3b815cdff57108e533e7313be32afd6e41dce9ee7f85e",
        model_digest = "sha256:9f73ba3fe5fefafcb9cda6d353b794bf67c3bd5c8406eda2d46d1988227f5ab5"
    );
}
