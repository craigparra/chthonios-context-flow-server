// Made once by flow emit, and never written again. This file is yours: write the body of image here.
package flows.shapes.bodies.called;

import flows.shapes.ImageInput;
import flows.shapes.Named;
import java.util.Optional;

/**
 * The relation node image of called. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered.
 */
public final class ImageBody {
    private ImageBody() {}

    public static Optional<Named> image(ImageInput input) {
        return Optional.empty();
    }
}
