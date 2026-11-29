language "1.0";
module coupling.moving_stock version "1";
import scicert.packages.dynamics version "1.0" as dyn;
let result = "Conservative closure on the original moving exchange schedule";
inference selected {
    definition = dyn.moving_box_history(
        request_digest = "sha256:4bfbfb7a5ab8656e638b0052155e9652797224317bb62e1f82a1f92522e21c99",
        packet_digest = "sha256:6e09b8a0832777ac93a338a343e92f7e7b05a3502efa63a95bc900c06366da7e",
        geometry_request_digest = "sha256:9299a0bb6409b184592b494cba8784059106678baa8b54e86edc8f9abcb415b6",
        model_digest = "sha256:93327c70c21654b439635fbb9cbd8b8f9f4449c7bcca39663284eaf762c61e5d"
    );
}
